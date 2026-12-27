import GearCube.Upper
/-! # If the search for "at least 18" succeeds, the position has no solution of 17 moves -/
namespace GearCube
variable {S : Setup}

/-! ## The sets contain what they should -/

theorem inLevel_iff {A s} : inLevel A s = true ↔ Has A s := Iff.rfl
theorem has_single {s} (v : Valid s) : Has (single s) s := by
  unfold Has single
  rw [rowOf_build _ v.1, if_pos rfl, Nat.testBit_shiftLeft]; simp
theorem has_keep (H : S.OK) {A s} (v : Valid s) (h : Has A s) : Has (spread S A) s :=
  (spread_iff H A v).2 ⟨.F, 0, s, by decide, v, h, rfl⟩
theorem turn_valid (H : S.OK) {m s} (v : Valid s) : Valid (turn S m s) := steps_valid H v _
theorem run_valid (H : S.OK) : ∀ {w s}, Valid s → Valid (run S s w)
  | [], _, v => v
  | _ :: w, _, v => run_valid H (w := w) (turn_valid H v)
theorem has_forth (H : S.OK) {A m s} (v : Valid s) (h : Has A s) : Has (spread S A) (turn S m s) :=
  (spread_iff H A (turn_valid H v)).2 ⟨m.face, m.amount % 4, s, by omega, v, h, rfl⟩
theorem has_back (H : S.OK) {A m s} (v : Valid s) (h : Has A (turn S m s)) : Has (spread S A) s := by
  refine (spread_iff H A v).2 ⟨m.face, (4 - m.amount % 4) % 4, _, by omega, turn_valid H v, h, ?_⟩
  unfold turn
  rw [← steps_add]
  by_cases e : m.amount % 4 = 0
  · rw [e]; rfl
  · rw [show (4 - m.amount % 4) % 4 + m.amount % 4 = 4 by omega]; exact steps_four H v

def grow (S : Setup) : Nat → Level → Level
  | 0, A => A
  | n + 1, A => spread S (grow S n A)
/-- Everything solved by `n` moves is in the set that grows from the solved position. -/
theorem ball (H : S.OK) : ∀ {n w s}, Valid s → w.length ≤ n → run S s w = S.start → Has (grow S n (single S.start)) s
  | 0, [], s, v, _, e => by rw [show s = S.start from e] at v ⊢; exact has_single v
  | n + 1, [], s, v, _, e => has_keep H v (ball H (n := n) (w := []) v (Nat.zero_le _) e)
  | n + 1, m :: w, s, v, hl, e => has_back H v (ball H (turn_valid H v) (Nat.le_of_succ_le_succ hl) e)
theorem grow_succ (A) : ∀ n, grow S (n + 1) A = grow S n (spread S A)
  | 0 => rfl
  | n + 1 => by rw [grow, grow_succ A n]; rfl
theorem reach (H : S.OK) : ∀ {n u s A}, Valid s → u.length ≤ n → Has A s → Has (grow S n A) (run S s u)
  | 0, [], _, _, _, _, h => h
  | n + 1, [], s, A, v, _, h => has_keep H v (reach H (n := n) (u := []) v (Nat.zero_le _) h)
  | n + 1, m :: u, s, A, v, hl, h => by
    rw [grow_succ]; show Has (grow S n _) (run S (turn S m s) u); exact reach H (turn_valid H v) (Nat.le_of_succ_le_succ hl) (has_forth H v h)

/-- `x` lies on a solution of `h` with 17 moves or fewer, after `i` moves. -/
def On (S : Setup) (h : St) (i : Nat) (x : St) : Prop := ∃ u v, run S h u = x ∧ u.length = i ∧ run S x v = S.start ∧ v.length + i ≤ 17

theorem on_ball (H : S.OK) {h} (vh : Valid h) {i x} (n) (e : 17 ≤ n + i) (o : On S h i x) : Has (grow S n (single S.start)) x := by
  obtain ⟨u, v, rfl, _, h2, h3⟩ := o
  exact ball H (run_valid H vh) (by omega) h2

theorem on_mid (H : S.OK) {h} (vh : Valid h) {N : Level}
    (hN : ∀ x, Valid x → Has (grow S 8 (single h)) x → Has (grow S 9 (single S.start)) x → Has N x) :
    ∀ d u v x, run S h u = x → u.length + d ≤ 8 → run S x v = S.start → v.length ≤ 9 + d → Has (grow S d N) x
  | 0, u, v, x, hu, l1, hv, l2 => by
    have vx : Valid x := hu ▸ run_valid H vh
    exact hN x vx (hu ▸ reach H vh l1 (has_single vh)) (ball H vx l2 hv)
  | d + 1, u, [], x, hu, l1, hv, _ => has_keep H (hu ▸ run_valid H vh) (on_mid H vh hN d u [] x hu (by omega) hv (Nat.zero_le _))
  | d + 1, u, m :: v, x, hu, l1, hv, l2 => by
    refine has_back H (m := m) (hu ▸ run_valid H vh) (on_mid H vh hN d (u ++ [m]) v _ ?_ ?_ hv (Nat.le_of_succ_le_succ l2))
    · rw [run_append, hu]; rfl
    · rw [List.length_append]; show u.length + 1 + d ≤ 8; omega

/-! ## Following sequences -/

def Covers (S : Setup) (h : St) : Nat → List (Option Level) → Prop
  | _, [] => True
  | i, A :: sets => (∀ B, A = some B → ∀ x, On S h (i + 1) x → Has B x) ∧ Covers S h (i + 1) sets

theorem follow_sound {left h} : ∀ {sets i s path v}, Covers S h i sets → follow S left sets s path = true →
    path.length = i → i + sets.length = 17 → run S h path.reverse = s → (∀ m ∈ v, m ∈ turns4) → v.length ≤ sets.length →
    run S s v = S.start → left (path.reverse ++ v) = true := by
  intro sets
  induction sets with
  | nil =>
    intro i s path v _ hf _ _ _ _ hl e
    have : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    subst this
    rw [follow, Bool.or_eq_true] at hf
    rw [List.append_nil]
    exact hf.resolve_left (by rw [show s = S.start from e]; simp)
  | cons A sets ih =>
    intro i s path v hc hf hp hi hr hm hl e
    rw [follow, Bool.and_eq_true] at hf
    cases v with
    | nil =>
      rw [List.append_nil]
      exact (Bool.or_eq_true _ _ ▸ hf.1).resolve_left (by rw [show s = S.start from e]; simp)
    | cons m v =>
      have a := List.all_eq_true.1 hf.2 m (hm m (List.mem_cons_self _ _))
      have hr2 : run S h (m :: path).reverse = turn S m s := by rw [List.reverse_cons, run_append, hr]; rfl
      have hl2 : v.length ≤ sets.length := Nat.le_of_succ_le_succ hl
      have hi2 : i + (sets.length + 1) = 17 := hi
      have ins : inside A (turn S m s) = true := by
        cases A with
        | none => rfl
        | some B => exact hc.1 B rfl _ ⟨_, v, hr2, by rw [List.length_reverse, List.length_cons, hp], e, by omega⟩
      simp only at a
      rw [if_pos ins] at a
      have := ih hc.2 a (by rw [List.length_cons, hp]) (by omega) hr2 (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hl2 e
      rwa [List.reverse_cons, List.append_assoc] at this

/-! ## What is left of the twists -/

theorem gearPt_eq (j) : gearPt j = C (8 + j) := rfl

theorem comb_is (H : S.OK) : ∀ {w s x}, Is S s x → (∀ j, j < 30 → x j ∈ pieces) → (∀ j, 8 ≤ j → j < 16 → (x j).kind = .gear) →
    ∀ cs, ∃ y, Comb 8 (vectors S s w) y ∧ ∀ j, j < 8 → comb w cs (cub (x (8 + j))) % 3 = y j % 3 := by
  intro w
  induction w with
  | nil => intro s x _ _ _ cs; exact ⟨_, .zero, fun _ _ => rfl⟩
  | cons m w ih =>
    intro s x hi hx hk cs
    cases cs with
    | nil => exact ⟨_, .zero, fun _ _ => rfl⟩
    | cons c cs =>
      have kt : ∀ j, 8 ≤ j → j < 16 → (act m (x j)).kind = .gear := fun j h1 h2 => by
        have := go_kind [m] (x j); rw [← hk j h1 h2, ← this]; rfl
      obtain ⟨y, h1, h2⟩ := ih (hi.turn H (m := m) hx) (fun j hj => act_mem (hx j hj)) kt cs
      have key : ∀ j, j < 8 → comb (m :: w) (c :: cs) (cub (x (8 + j))) = comb w cs (cub (act m (x (8 + j)))) + c * vec m.face (cub (x (8 + j))) := by
        intro j hj
        show comb w cs (cub (go [m] (cub (x (8 + j))))) + _ = _
        rw [gear_turn hx hk (by omega) (by omega)]
      unfold vectors
      split
      · refine ⟨fun j => y j + c * (through (slot m.face) (S.T.gear.getD s.i [])).getD j 0, ?_, fun j hj => ?_⟩
        · refine Comb.mul (List.mem_cons_self _ _) ?_ c
          exact h1.weaken fun v hv => List.mem_cons_of_mem _ hv
        · have ve := vector_entry H (f := m.face) hi hk hj
          have := h2 j hj
          rw [key j hj]; simp only [ve]; omega
      · next hs =>
        refine ⟨y, h1, fun j hj => ?_⟩
        rw [key j hj, vec_free (by simpa using hs), Nat.mul_zero, Nat.add_zero, h2 j hj]

def sum8 (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
theorem dot_sum8 {f v : List Nat} (hf : f.length = 8) (hv : v.length = 8) : dot f v = sum8 fun j => f.getD j 0 * v.getD j 0 := by
  match f, v, hf, hv with
  | [a, b, c, d, e, f, g, h], [a', b', c', d', e', f', g', h'], _, _ => simp [dot, sum8, List.getD]; omega
theorem sum8_congr {f g : Nat → Nat} (h : ∀ j, j < 8 → f j % 3 = g j % 3) : sum8 f % 3 = sum8 g % 3 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  unfold sum8; omega
theorem sum8_add (f g : Nat → Nat) : (sum8 fun j => f j + g j) = sum8 f + sum8 g   := by simp only [sum8]; omega

theorem comb_zero {vs y} {f : List Nat} (h : Comb 8 vs y) (hv : ∀ v ∈ vs, (sum8 fun j => f.getD j 0 * v.getD j 0) % 3 = 0) :
    (sum8 fun j => f.getD j 0 * y j) % 3 = 0 := by
  induction h with
  | zero => rfl
  | add hu _ ih =>
    have a := hv _ hu
    rw [show (fun j => f.getD j 0 * _) = fun j => f.getD j 0 * _ + f.getD j 0 * _ from funext fun j => Nat.mul_add _ _ _, sum8_add]
    omega
  | congr _ e ih =>
    exact (sum8_congr fun j hj => by rw [Nat.mul_mod, ← e j hj, ← Nat.mul_mod]).trans ih

theorem ternary_length : ∀ n, ∀ l ∈ ternary n, l.length = n
  | 0, l, h => by rw [List.mem_singleton.1 h]; rfl
  | n + 1, l, h => by
    obtain ⟨a, h1, h2⟩ := List.mem_bind.1 h
    have := ternary_length n a h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> simp [this]

theorem shift_t {i} {p : Pt} (h : p.kind = .gear) : (shift i p).t = (p.t + i) % 3 := by unfold shift; rw [h]

theorem twistLeft_sound (H : S.OK) {g w} (h : twistLeft S (ternary 8) g (run S S.start g) w = true) (cs) :
    ¬ ∀ p ∈ pieces, go w (tw (comb w cs) (go g p)) = p := by
  intro hs
  unfold twistLeft at h
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have fl := ternary_length 8 f hf
  have hi := run_is H g
  have hx : ∀ j, j < 30 → go g (C j) ∈ pieces := fun j hj => go_mem g (C_mem j hj).1
  have hk : ∀ j, 8 ≤ j → j < 16 → (go g (C j)).kind = .gear := fun j h1 h2 => by rw [go_kind]; exact gear_places j (by omega) h1 h2
  obtain ⟨y, h1, h2⟩ := comb_is H (w := w) hi hx hk cs
  have z := comb_zero (f := f) h1 fun v hv => by
    have := h.1 v hv
    rw [beq_iff_eq, dot_sum8 fl (vectors_length H hi.valid v hv)] at this; exact this
  have t0 : ∀ j, j < 8 → (C (8 + j)).t = 0 := by decide
  have e : ∀ j, j < 8 → ((go w (go g (C (8 + j)))).t + y j) % 3 = 0 := by
    intro j hj
    have a := congrArg Pt.t (hs (C (8 + j)) (C_mem _ (by omega)).1)
    unfold tw at a
    rw [go_shift w (hx _ (by omega)), shift_t (by rw [go_kind]; exact hk _ (by omega) (by omega)), t0 j hj] at a
    have := h2 j hj; omega
  have b := h.2
  rw [dot_sum8 fl (by rw [List.length_map]; rfl)] at b
  have c : (sum8 fun j => f.getD j 0 * ((List.range 8).map fun j => (go w (go g (gearPt j))).t).getD j 0) % 3 = 0 := by
    have r : ∀ j, j < 8 → ((List.range 8).map fun j => (go w (go g (gearPt j))).t).getD j 0 = (go w (go g (C (8 + j)))).t := by
      intro j hj
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    have s1 := sum8_congr (f := fun j => f.getD j 0 * ((List.range 8).map fun j => (go w (go g (gearPt j))).t).getD j 0 + f.getD j 0 * y j)
      (g := fun _ => 0) fun j hj => by
        simp only
        rw [r j hj, ← Nat.mul_add, Nat.mul_mod, e j hj]; rfl
    rw [sum8_add] at s1
    have : sum8 (fun _ => 0) % 3 = 0 := rfl
    omega
  rw [c] at b; exact absurd b (by decide)

/-! ## Every sequence is one of those followed -/

def low (w : List Move) : List Move := w.map fun m => ⟨m.face, m.amount % 4⟩
def high (w : List Move) : List Nat := w.map fun m => m.amount / 4
theorem bend_low {w} (h : Legal w) : bendAll (low w) (high w) = w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    show bend ⟨m.face, m.amount % 4⟩ (m.amount / 4) ++ bendAll (low w) (high w) = m :: w
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    have := h m (List.mem_cons_self _ _)
    unfold bend
    simp only
    split
    · next hs =>
      rw [order_side hs] at this
      rw [Nat.mod_add_div, Nat.mod_eq_of_lt this.2, if_neg (by omega)]; rfl
    · next hs =>
      have o : order m.face = 4 := by revert hs; cases m.face <;> decide
      rw [o] at this
      rw [Nat.mod_eq_of_lt this.2]; rfl
theorem low_turns {w} (h : Legal w) : ∀ m ∈ low w, m ∈ turns4 := by
  intro m hm
  obtain ⟨⟨f, a⟩, hk, rfl⟩ := List.mem_map.1 hm
  have := h _ hk
  have key : ∀ f a, a < 12 → 1 ≤ a ∧ a < order f → (⟨f, a % 4⟩ : Move) ∈ turns4 := by intro f; cases f <;> decide
  have o : ∀ f, order f ≤ 12 := by intro f; cases f <;> decide
  exact key f a (Nat.lt_of_lt_of_le this.2 (o f)) this
theorem run_low : ∀ {w s}, run S s (low w) = run S s w
  | [], _ => rfl
  | m :: w, s => by
    show run S (steps S m.face (m.amount % 4 % 4) s) (low w) = _
    rw [Nat.mod_mod, run_low (w := w)]; rfl

/-- **If the tables are right and the search says yes, no 17 moves solve the position made by `g`.** -/
theorem at_least_18_of_search (hS : S.ok = true) {g} (hg : Legal g) (h : lowerSearch S g = true) :
    ∀ s, Legal s → Solves g s → 18 ≤ s.length := by
  have H := S.ok_iff hS
  intro w hw hs
  apply Nat.le_of_not_lt
  intro hl
  have vh := (run_is H g).valid
  have hsolved : run S (run S S.start g) w = S.start := by
    have a := run_is H (g ++ w)
    rw [← run_append]
    exact solved_run H (fun p hp => by rw [go_append]; exact hs p hp)
  have mid : ∀ d x i, i + d = 8 → On S (run S S.start g) i x →
      Has (grow S d (build fun r => rowOf (grow S 8 (single (run S S.start g))) r &&& newRow S (grow S 8 (single S.start)) r)) x := by
    intro d x i e ⟨u, v, h1, h2, h3, h4⟩
    refine on_mid H vh (fun x vx a b => ?_) d u v x h1 (by omega) h3 (by omega)
    unfold Has at a b ⊢
    rw [rowOf_build _ vx.1, Nat.testBit_and, a, Bool.true_and]
    have : grow S 9 (single S.start) = build (newRow S (grow S 8 (single S.start))) := rfl
    rw [this, rowOf_build _ vx.1] at b; exact b
  have cover := fun n i (e : 17 ≤ n + i) x => on_ball H vh (x := x) n e
  have := follow_sound (S := S) (h := run S S.start g) (i := 0) (path := []) (v := low w) ?_ h rfl rfl rfl (low_turns hw)
    (by unfold low; rw [List.length_map]; exact Nat.le_of_lt_succ hl) (by rw [run_low]; exact hsolved)
  · refine twistLeft_sound H this (high w) fun p hp => ?_
    show go (low w) (tw (comb (low w) (high w)) (go g p)) = p
    rw [← bendAll_go (low w) (high w) (go_mem g hp), bend_low hw]; exact hs p hp
  · have none' : ∀ {i} B, (none : Option Level) = some B → ∀ x, On S (run S S.start g) i x → Has B x := fun _ e => by cases e
    have some' : ∀ {i} A, (∀ x, On S (run S S.start g) i x → Has A x) → ∀ B, some A = some B → ∀ x, On S (run S S.start g) i x → Has B x :=
      fun A h B e => by cases e; exact h
    exact ⟨none', none', none', none', some' _ fun x => mid 3 x 5 rfl, some' _ fun x => mid 2 x 6 rfl, some' _ fun x => mid 1 x 7 rfl,
      some' _ fun x => mid 0 x 8 rfl, some' _ (cover 8 9 (by decide)), some' _ (cover 7 10 (by decide)), some' _ (cover 6 11 (by decide)),
      some' _ (cover 5 12 (by decide)), some' _ (cover 4 13 (by decide)), some' _ (cover 3 14 (by decide)), some' _ (cover 2 15 (by decide)),
      some' _ (cover 1 16 (by decide)), some' _ (cover 0 17 (by decide)), trivial⟩

end GearCube
