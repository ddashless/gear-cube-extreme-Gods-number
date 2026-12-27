import GearCube.Rows
/-! # The twist test is right -/
namespace GearCube

/-- `x` is a combination of the vectors in `vs`, in the first `d` entries, modulo 3. -/
inductive Comb (d : Nat) (vs : List (List Nat)) : (Nat → Nat) → Prop
  | zero : Comb d vs fun _ => 0
  | add {v x} : v ∈ vs → Comb d vs x → Comb d vs fun j => x j + v.getD j 0
  | congr {x y} : Comb d vs x → (∀ j, j < d → x j % 3 = y j % 3) → Comb d vs y

namespace Comb
variable {d : Nat} {vs : List (List Nat)}
theorem mul {v x} (hv : v ∈ vs) (h : Comb d vs x) : ∀ c, Comb d vs fun j => x j + c * v.getD j 0
  | 0 => h.congr fun j _ => by rw [Nat.zero_mul, Nat.add_zero]
  | c + 1 => ((mul hv h c).add hv).congr fun j _ => by rw [Nat.succ_mul, Nat.add_assoc]
theorem split {v x} (h : Comb d (v :: vs) x) : ∃ c y, Comb d vs y ∧ ∀ j, j < d → x j % 3 = (y j + c * v.getD j 0) % 3 := by
  induction h with
  | zero => exact ⟨0, _, .zero, fun j _ => by rw [Nat.zero_mul]⟩
  | add hu _ ih =>
    obtain ⟨c, y, h1, h2⟩ := ih
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨c + 1, y, h1, fun j hj => by have := h2 j hj; simp only [Nat.succ_mul]; omega⟩
    · exact ⟨c, _, h1.add hu, fun j hj => by have := h2 j hj; simp only; omega⟩
  | congr _ e ih =>
    obtain ⟨c, y, h1, h2⟩ := ih
    exact ⟨c, y, h1, fun j hj => by rw [← e j hj, h2 j hj]⟩
theorem weaken {x us} (h : Comb d vs x) (hs : ∀ v ∈ vs, v ∈ us) : Comb d us x := by
  induction h with
  | zero => exact .zero
  | add hu _ ih => exact ih.add (hs _ hu)
  | congr _ e ih => exact ih.congr e
theorem nil {x} (h : Comb d [] x) : ∀ j, j < d → x j % 3 = 0 := by
  induction h with
  | zero => exact fun _ _ => rfl
  | add hu _ _ => cases hu
  | congr _ e ih => exact fun j hj => by rw [← e j hj, ih j hj]
end Comb

theorem arith (v u : Nat) (h : u % 3 ≠ 0) : (v + (2 * v * u % 3) * u) % 3 = 0 := by
  have e : (v + (2 * v * u % 3) * u) % 3 = (v % 3 + (2 * (v % 3) * (u % 3) % 3) * (u % 3)) % 3 := by simp [Nat.add_mod, Nat.mul_mod]
  have : ∀ a, a < 3 → ∀ b, b < 3 → b ≠ 0 → (a + (2 * a * b % 3) * b) % 3 = 0 := by decide
  rw [e]; exact this _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h
theorem arith2 (t u : Nat) (h : u % 3 ≠ 0) : (t * u * u) % 3 = t % 3 := by
  have e : (t * u * u) % 3 = ((t % 3) * (u % 3) * (u % 3)) % 3 := by simp [Nat.mul_mod]
  have : ∀ a, a < 3 → ∀ b, b < 3 → b ≠ 0 → (a * b * b) % 3 = a := by decide
  rw [e]; exact this _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h

theorem getD_drop1 (l : List Nat) (j) : (l.drop 1).getD j 0 = l.getD (j + 1) 0 := by
  cases l <;> rfl
theorem headD_getD (l : List Nat) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl
theorem getD_zipWith {f : Nat → Nat → Nat} : ∀ {a b : List Nat} {j}, j < a.length → j < b.length →
    (List.zipWith f a b).getD j 0 = f (a.getD j 0) (b.getD j 0)
  | x :: a, y :: b, 0, _, _ => rfl
  | x :: a, y :: b, j + 1, h1, h2 => getD_zipWith (a := a) (b := b) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem generates_sound : ∀ d vs, (∀ v ∈ vs, v.length = d) → generates d vs = true → ∀ t, Comb d vs t
  | 0, vs, _, _, t => Comb.zero.congr fun j hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, vs, hl, h, t => by
    rw [generates] at h
    split at h
    · cases h
    · next u hu =>
      have um : u ∈ vs := List.mem_of_find?_eq_some hu
      have u0 : u.getD 0 0 % 3 ≠ 0 := by
        have := List.find?_some hu
        rw [← headD_getD]; simpa using this
      have ul := hl u um
      simp only [headD_getD] at h
      generalize hvs' : (vs.map fun v => _) = vs' at h
      have elim : ∀ v' ∈ vs', ∃ v ∈ vs, v'.length = d ∧ ∀ j, j < d → v'.getD j 0 % 3 = (v.getD (j + 1) 0 + (2 * v.getD 0 0 * u.getD 0 0 % 3) * u.getD (j + 1) 0) % 3 := by
        intro v' hv'
        rw [← hvs'] at hv'
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        have vl := hl v hv
        refine ⟨v, hv, ?_⟩
        split
        · next c0 => exact ⟨by simp [vl], fun j _ => by rw [c0, Nat.zero_mul, Nat.add_zero, getD_drop1]⟩
        · refine ⟨by simp [vl, ul], fun j hj => ?_⟩
          rw [getD_zipWith (by simp [vl]; exact hj) (by simp [ul]; exact hj), Nat.mod_mod, getD_drop1, getD_drop1]
      have ih := generates_sound d vs' (fun v' hv' => by obtain ⟨_, _, h, _⟩ := elim v' hv'; exact h) h
      have lift : ∀ x, Comb d vs' x → ∃ y, Comb (d + 1) vs y ∧ y 0 % 3 = 0 ∧ ∀ j, j < d → y (j + 1) % 3 = x j % 3 := by
        intro x hx
        induction hx with
        | zero => exact ⟨_, .zero, rfl, fun _ _ => rfl⟩
        | congr _ e ih =>
          obtain ⟨y, h1, h2, h3⟩ := ih
          exact ⟨y, h1, h2, fun j hj => by rw [h3 j hj, e j hj]⟩
        | add hv' _ ih =>
          obtain ⟨y, h1, h2, h3⟩ := ih
          obtain ⟨v, hv, _, e⟩ := elim _ hv'
          refine ⟨_, (h1.add hv).mul um (2 * v.getD 0 0 * u.getD 0 0 % 3), ?_, fun j hj => ?_⟩
          · have := arith (v.getD 0 0) _ u0; first | omega | (simp only; omega)
          · have := e j hj; have := h3 j hj; simp only; omega
      obtain ⟨y, h1, h2, h3⟩ := lift (fun j => t (j + 1) + 2 * (t 0 * u.getD 0 0 * u.getD (j + 1) 0)) (ih _)
      refine (h1.mul um (t 0 * u.getD 0 0)).congr fun j hj => ?_
      cases j with
      | zero => have := arith2 (t 0) _ u0; omega
      | succ j => have := h3 j (Nat.lt_of_succ_lt_succ hj); omega

/-! ## The vectors of a sequence -/

variable {S : Setup}
theorem slot_vec : ∀ f, ∀ y, y < 8 → (slot f).getD y 0 = vec f (C (8 + y)) := by intro f; cases f <;> decide
theorem vectors_length (H : S.OK) : ∀ {w s}, Valid s → ∀ v ∈ vectors S s w, v.length = 8
  | [], _, _, _, h => by cases h
  | m :: w, s, vs, v, h => by
    have vt : Valid (turn S m s) := steps_valid H vs _
    unfold vectors at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · have G := H.gear .F s.i vs.2
        simp only [Setup.gearOK, Bool.and_eq_true, beq_iff_eq] at G
        rw [through, List.length_map]; exact G.1.2
      · exact vectors_length H vt v h
    · exact vectors_length H vt v h

theorem gear_places : ∀ j, j < 30 → 8 ≤ j → j < 16 → (C j).kind = .gear := by decide
theorem gear_core {p : Pt} (h : p.kind = .gear) : core p = cub p := by unfold core cub; rw [h]
theorem vec_cub (f p) : vec f (cub p) = vec f p := by cases f <;> rfl

theorem gear_turn {m : Move} {x : Nat → Pt} (hx : ∀ j, j < 30 → x j ∈ pieces) (hk : ∀ j, 8 ≤ j → j < 16 → (x j).kind = .gear)
    {j} (h1 : 8 ≤ j) (h2 : j < 16) : cub (go [m] (cub (x j))) = cub (act m (x j)) := by
  have a := hx j (by omega)
  have b := (core_mem _ a)
  have : core (go [m] (cub (x j))) = core (go [m] (x j)) := by
    rw [← gear_core (hk j h1 h2)]; exact core_go b.1 a b.2.1 [m]
  rw [gear_core (by rw [go_kind]; exact hk j h1 h2), gear_core (by rw [go_kind]; exact hk j h1 h2)] at this
  exact this
theorem vector_entry (H : S.OK) {f s x} (hi : Is S s x) (hk : ∀ j, 8 ≤ j → j < 16 → (x j).kind = .gear) {j} (hj : j < 8) :
    (through (slot f) (S.T.gear.getD s.i [])).getD j 0 = vec f (cub (x (8 + j))) := by
  have G := H.gear .F s.i hi.valid.2
  simp only [Setup.gearOK, Bool.and_eq_true, beq_iff_eq] at G
  have l8 : (S.gear s.i).length = 8 := G.1.2
  show (through (slot f) (S.gear s.i)).getD j 0 = _
  rw [getD_through (by rw [l8]; exact hj)]
  have a := (hi.small (8 + j) (by omega)).2.1 (by omega) (by omega)
  have b := hi.eq (8 + j) (by omega)
  have lk : look S s (8 + j) = 8 + (S.gear s.i).getD j 0 := by
    unfold look; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [lk] at a b
  rw [slot_vec _ _ (by omega), b, gear_core (hk _ (by omega) (by omega))]

theorem comb_of (H : S.OK) : ∀ {w s x t}, Is S s x → (∀ j, j < 30 → x j ∈ pieces) → (∀ j, 8 ≤ j → j < 16 → (x j).kind = .gear) →
    Comb 8 (vectors S s w) t → ∃ cs, ∀ j, j < 8 → comb w cs (cub (x (8 + j))) % 3 = t j % 3 := by
  intro w
  induction w with
  | nil => intro s x t _ _ _ h; exact ⟨[], fun j hj => (h.nil j hj).symm⟩
  | cons m w ih =>
    intro s x t hi hx hk h
    have kt : ∀ j, 8 ≤ j → j < 16 → (act m (x j)).kind = .gear := fun j h1 h2 => by
      have := go_kind [m] (x j); rw [← hk j h1 h2, ← this]; rfl
    have hit := hi.turn H (m := m) hx
    have hxt : ∀ j, j < 30 → act m (x j) ∈ pieces := fun j hj => act_mem (hx j hj)
    have cu : ∀ j, 8 ≤ j → j < 16 → cub (go [m] (cub (x j))) = cub (act m (x j)) := fun j h1 h2 => gear_turn hx hk h1 h2
    unfold vectors at h
    split at h
    · obtain ⟨c, y, h1, h2⟩ := h.split
      obtain ⟨cs, h3⟩ := ih hit hxt kt h1
      refine ⟨c :: cs, fun j hj => ?_⟩
      show (comb w cs (cub (go [m] (cub (x (8 + j))))) + c * vec m.face (cub (x (8 + j)))) % 3 = _
      have e := vector_entry H (f := m.face) hi hk hj
      rw [h2 j hj, e, cu _ (by omega) (by omega)]
      have := h3 j hj; omega
    · next hs =>
      obtain ⟨cs, h3⟩ := ih hit hxt kt h
      refine ⟨0 :: cs, fun j hj => ?_⟩
      show (comb w cs (cub (go [m] (cub (x (8 + j))))) + 0 * vec m.face (cub (x (8 + j)))) % 3 = _
      rw [cu _ (by omega) (by omega), Nat.zero_mul, Nat.add_zero, h3 j hj]

theorem shift_plain {p : Pt} (h : p.kind ≠ .gear) (i) : shift i p = p := by
  obtain ⟨k, x, y, z, t⟩ := p
  cases k <;> first | rfl | exact absurd rfl h
theorem gear_place : ∀ p ∈ pieces, p.kind = .gear → ∃ j, j < 8 ∧ cub p = C (8 + j) := by decide

/-- Every position in the class `s` can be solved in `n` moves, whatever its twists. -/
def Good (S : Setup) (n : Nat) (s : St) : Prop := ∀ g, Legal g → run S S.start g = s → Full n g

theorem good_of (H : S.OK) {n g} (hg : Legal g) (h : Full n g) : Good S n (run S S.start g) :=
  fun _ _ e => full_same h (same_of_run H hg e.symm)

theorem neg_neg {w} (h : Legal w) : neg (neg w) = w := by
  unfold neg
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro m hm
  have := h m hm
  show (⟨m.face, order m.face - (order m.face - m.amount)⟩ : Move) = m
  rw [Nat.sub_sub_self (Nat.le_of_lt this.2)]

theorem leaf_sound (H : S.OK) {w s} (h : s ∈ leaf S w) : Good S w.length s := by
  unfold leaf at h
  split at h
  · next c =>
    rw [Bool.and_eq_true, List.all_eq_true] at c
    have hw : Legal w := fun m hm => by
      have := of_decide_eq_true (c.1 m hm)
      refine ⟨this.1, Nat.lt_of_lt_of_le this.2 ?_⟩
      cases m.face <;> decide
    have gen := generates_sound 8 _ (vectors_length H (start_is H).valid) c.2
    have full : Full w.length (neg w) := test_full fun v => by
      obtain ⟨cs, hcs⟩ := comb_of H (start_is H) (fun j hj => (C_mem j hj).1) (fun j h1 h2 => gear_places j (by omega) h1 h2)
        (gen fun j => 2 * v (C (8 + j)))
      refine ⟨w, cs, hw, Nat.le_refl _, fun p hp => ?_⟩
      have m1 := go_mem (neg w) hp
      rw [tw_tw]
      have : tw (fun q => comb w cs q + v q) (go (neg w) p) = go (neg w) p := by
        by_cases k : (go (neg w) p).kind = .gear
        · obtain ⟨j, hj, e⟩ := gear_place _ m1 k
          refine tw_zero m1 ?_
          have a := hcs j hj
          have : cub (C (8 + j)) = C (8 + j) := by rw [← e]; rfl
          rw [this] at a
          simp only [e]; omega
        · exact shift_plain k _
      rw [this]; exact go_neg' hw hp
    rcases List.mem_cons.1 h with rfl | h
    · exact good_of H (neg_legal hw) full
    · rw [List.mem_singleton.1 h]
      have := good_of H (neg_legal (neg_legal hw)) (full_neg full (neg_legal hw))
      rwa [neg_neg hw] at this
  · cases h

end GearCube
