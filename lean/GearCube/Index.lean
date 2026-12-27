import GearCube.Search
import GearCube.Cover
/-! # What the tables must satisfy, and what follows for sequences of moves -/
namespace GearCube

theorem allBelow_iff {n p} : allBelow n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self _), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def C (j : Nat) : Pt := cores.getD j ⟨.corner, 0, 0, 0, 0⟩
def flip : Face → Nat
  | .F | .R => 0
  | .U | .D => 1

namespace Setup
variable (S : Setup)
def gear (i : Nat) : List Nat := S.T.gear.getD i []
def corner (n : Nat) : List Nat := S.T.corner.getD n []
def rest (z : Nat) : List Nat := S.T.rest.getD z []
def odd (i : Nat) : Nat := S.T.odd.getD i 0
def gearT (f : Face) (i : Nat) : Nat := (S.T.gearT.getD f.num #[]).getD i 0
def cornerT (f : Face) (k : Nat) : Nat := (S.T.cornerT.getD f.num #[]).getD k 0
def restT (f : Face) (z : Nat) : Nat := (S.T.restT.getD f.num #[]).getD z 0
def rowT (f : Face) (r : Nat) : Nat := (S.T.rowT.getD f.num #[]).getD r 0

def gearOK (f : Face) (i : Nat) : Bool :=
  let i' := S.gearT f i
  decide (i' < 40320) && S.gear i' == through (gearMove f) (S.gear i) && S.odd i' == (S.odd i + flip f) % 2 &&
  S.gearT f (S.gearT f (S.gearT f i')) == i && (S.gear i).length == 8 && decide (S.odd i < 2)
def cornerOK (f : Face) (k : Nat) : Bool :=
  decide (S.cornerT f k < 20160) && allBelow 2 fun b =>
    S.corner (2 * S.cornerT f k + (b + flip f) % 2) == through (cornerMove f) (S.corner (2 * k + b)) && (S.corner (2 * k + b)).length == 8
def restOK (f : Face) (z : Nat) : Bool :=
  decide (S.restT f z < 24) && S.rest (S.restT f z) == through (restMove f) (S.rest z) && (S.rest z).length == 14
def rowOK (f : Face) (r : Nat) : Bool :=
  let b := S.back f r
  S.rowT f r == 20160 * S.restT f (r / 20160) + S.cornerT f (r % 20160) &&
  S.rowT f (S.rowT f (S.rowT f (S.rowT f r))) == r && S.rowT f b == r && decide (b < 483840)
/-- The exchanges of a face do to a row what the turn does to the gears. -/
def netOK (f : Face) (j : Nat) : Bool :=
  let n := S.nets.getD f.num []
  let i := networkFrom n j
  decide (i < 40320) && S.gearT f i == j && networkFrom n (S.gearT f j) == j
def masksOK (f : Face) : Bool := (S.nets.getD f.num []).all fun st => st.2 &&& (st.2 <<< st.1) == 0
def startOK : Bool :=
  decide (S.start.r < 483840) && decide (S.start.i < 40320) && S.gear S.start.i == List.range 8 &&
  S.corner (2 * (S.start.r % 20160) + S.odd S.start.i) == List.range 8 && S.rest (S.start.r / 20160) == List.range 14

/-- Nothing else in the tables looks like the solved position. -/
def uniqueOK : Bool :=
  allBelow 40320 (fun i => S.gear i != List.range 8 || i == S.start.i) &&
  allBelow 20160 (fun k => allBelow 2 fun b => S.corner (2 * k + b) != List.range 8 || k == S.start.r % 20160) &&
  allBelow 24 (fun z => S.rest z != List.range 14 || z == S.start.r / 20160)

/-- Everything the proofs need from the tables. -/
def ok : Bool := (S.startOK && S.uniqueOK) && faces.all fun f =>
  allBelow 40320 (S.gearOK f) && allBelow 20160 (S.cornerOK f) && allBelow 24 (S.restOK f) &&
  allBelow 483840 (S.rowOK f) && allBelow 40320 (S.netOK f) && S.masksOK f

structure OK : Prop where
  start : S.startOK = true
  unique : S.uniqueOK = true
  gear : ∀ f i, i < 40320 → S.gearOK f i = true
  corner : ∀ f k, k < 20160 → S.cornerOK f k = true
  rest : ∀ f z, z < 24 → S.restOK f z = true
  row : ∀ f r, r < 483840 → S.rowOK f r = true
  net : ∀ f j, j < 40320 → S.netOK f j = true
  masks : ∀ f, S.masksOK f = true

theorem ok_iff (h : S.ok = true) : S.OK := by
  unfold ok at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h2 : ∀ f, _ := fun f => h.2 f (by cases f <;> decide)
  simp only [Bool.and_eq_true] at h2
  have h1 := Bool.and_eq_true _ _ ▸ h.1
  exact ⟨h1.1, h1.2, fun f => allBelow_iff.1 (h2 f).1.1.1.1.1, fun f => allBelow_iff.1 (h2 f).1.1.1.1.2, fun f => allBelow_iff.1 (h2 f).1.1.1.2,
    fun f => allBelow_iff.1 (h2 f).1.1.2, fun f => allBelow_iff.1 (h2 f).1.2, fun f => (h2 f).2⟩

end Setup

def Valid (s : St) : Prop := s.r < 483840 ∧ s.i < 40320

/-- The code of the place where the sticker with code `j` is. -/
def look (S : Setup) (s : St) (j : Nat) : Nat :=
  if j < 8 then (S.corner (2 * (s.r % 20160) + S.odd s.i)).getD j 0
  else if j < 16 then 8 + (S.gear s.i).getD (j - 8) 0
  else 16 + (S.rest (s.r / 20160)).getD (j - 16) 0

theorem getD_through {m l : List Nat} {j} (h : j < l.length) : (through m l).getD j 0 = m.getD (l.getD j 0) 0 := by
  unfold through
  induction l generalizing j with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a l ih => cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

/-- The three parts of a code move do not mix. -/
theorem code_parts : ∀ f, (∀ x, x < 8 → C ((cornerMove f).getD x 0) = core (small f (C x))) ∧
    (∀ x, x < 8 → C (8 + (gearMove f).getD x 0) = core (small f (C (8 + x)))) ∧
    (∀ x, x < 14 → C (16 + (restMove f).getD x 0) = core (small f (C (16 + x)))) ∧
    (∀ x, x < 8 → (cornerMove f).getD x 0 < 8) ∧ (∀ x, x < 8 → (gearMove f).getD x 0 < 8) ∧ (∀ x, x < 14 → (restMove f).getD x 0 < 14) := by
  intro f; cases f <;> decide

/-- Codes stay in their own part. -/
def Small (S : Setup) (s : St) : Prop := ∀ j, j < 30 →
  (j < 8 → look S s j < 8) ∧ (8 ≤ j → j < 16 → 8 ≤ look S s j ∧ look S s j < 16) ∧ (16 ≤ j → 16 ≤ look S s j ∧ look S s j < 30)

theorem step_eq {S : Setup} (f s) : step S f s = ⟨S.rowT f s.r, S.gearT f s.i⟩ := rfl

theorem step_ok {S : Setup} (H : S.OK) {f s} (hs : Valid s) (hc : Small S s) :
    Valid (step S f s) ∧ Small S (step S f s) ∧ ∀ j, j < 30 → C (look S (step S f s) j) = core (small f (C (look S s j))) := by
  obtain ⟨hr, hi⟩ := hs
  have G := H.gear f s.i hi
  have K := H.corner f (s.r % 20160) (Nat.mod_lt _ (by decide))
  have Z := H.rest f (s.r / 20160) (by omega)
  have R := H.row f s.r hr
  simp only [Setup.gearOK, Setup.cornerOK, Setup.restOK, Setup.rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allBelow_iff] at G K Z R
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, _⟩, g4⟩, g5⟩ := G
  obtain ⟨k1, k2⟩ := K
  obtain ⟨k3, k4⟩ := k2 (S.odd s.i) g5
  obtain ⟨⟨z1, z2⟩, z3⟩ := Z
  have r1 := R.1.1.1
  have e1 : S.rowT f s.r / 20160 = S.restT f (s.r / 20160) := by rw [r1]; omega
  have e2 : S.rowT f s.r % 20160 = S.cornerT f (s.r % 20160) := by rw [r1]; omega
  obtain ⟨P1, P2, P3, P4, P5, P6⟩ := code_parts f
  have key : ∀ j, j < 30 → C (look S (step S f s) j) = core (small f (C (look S s j))) ∧
      (j < 8 → look S (step S f s) j < 8) ∧ (8 ≤ j → j < 16 → 8 ≤ look S (step S f s) j ∧ look S (step S f s) j < 16) ∧
      (16 ≤ j → 16 ≤ look S (step S f s) j ∧ look S (step S f s) j < 30) := by
    intro j hj
    obtain ⟨c1, c2, c3⟩ := hc j hj
    rw [step_eq]
    unfold look at c1 c2 c3 ⊢
    simp only
    split
    · next h =>
      have c := c1 h
      rw [if_pos h] at c
      rw [e2, g3, k3, getD_through (by rw [k4]; exact h)]
      exact ⟨P1 _ c, fun _ => P4 _ c, fun h2 => by omega, fun h2 => by omega⟩
    · next h =>
      split
      · next h2 =>
        have c := c2 (by omega) h2
        rw [if_neg h, if_pos h2] at c
        rw [g2, getD_through (by rw [g4]; omega)]
        exact ⟨P2 _ (by omega), fun h3 => absurd h3 h, fun _ _ => by have := P5 _ (show (S.gear s.i).getD (j - 8) 0 < 8 by omega); omega, fun h3 => by omega⟩
      · next h2 =>
        have c := c3 (by omega)
        rw [if_neg h, if_neg h2] at c
        rw [e1, z2, getD_through (by rw [z3]; omega)]
        exact ⟨P3 _ (by omega), fun h3 => absurd h3 h, fun _ h3 => absurd h3 h2, fun _ => by have := P6 _ (show (S.rest (s.r / 20160)).getD (j - 16) 0 < 14 by omega); omega⟩
  exact ⟨⟨by rw [step_eq, r1]; show 20160 * _ + _ < _; omega, g1⟩, fun j hj => (key j hj).2, fun j hj => (key j hj).1⟩

/-! ## Untwisted positions -/

theorem core_facts : ∀ f, ∀ p ∈ pieces, core (small f p) = core (small f (core p)) ∧ core (rep f 4 p) = core p := by
  intro f; cases f <;> decide
theorem core_mem : ∀ p ∈ pieces, core p ∈ pieces ∧ core (core p) = core p ∧ ∃ j, j < 30 ∧ C j = core p := by decide
theorem C_mem : ∀ j, j < 30 → C j ∈ pieces ∧ core (C j) = C j := by decide

theorem core_small {f p q} (hp : p ∈ pieces) (hq : q ∈ pieces) (e : core p = core q) : core (small f p) = core (small f q) := by
  rw [(core_facts f p hp).1, (core_facts f q hq).1, e]
theorem core_rep {f p q} (hp : p ∈ pieces) (hq : q ∈ pieces) (e : core p = core q) : ∀ n, core (rep f n p) = core (rep f n q)
  | 0 => e
  | n + 1 => core_small (rep_mem hp n) (rep_mem hq n) (core_rep hp hq e n)
theorem core_rep_mod {f p} (hp : p ∈ pieces) (n) : core (rep f (n % 4) p) = core (rep f n p) := by
  have : ∀ a b, core (rep f (4 * a + b) p) = core (rep f b p) := by
    intro a b
    induction a with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ a ih =>
      rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ 4, rep_add, (core_facts f _ (rep_mem hp _)).2, ih]
  have h := this (n / 4) (n % 4)
  rw [Nat.div_add_mod] at h; exact h.symm
theorem core_go {p q} (hp : p ∈ pieces) (hq : q ∈ pieces) (e : core p = core q) : ∀ w, core (go w p) = core (go w q) := by
  intro w
  induction w generalizing p q with
  | nil => exact e
  | cons m w ih => exact ih (act_mem hp) (act_mem hq) (core_rep hp hq e _)

/-- `s` is the untwisted position that `x` describes. -/
structure Is (S : Setup) (s : St) (x : Nat → Pt) : Prop where
  valid : Valid s
  small : Small S s
  eq : ∀ j, j < 30 → C (look S s j) = core (x j)

theorem Is.steps {S : Setup} (H : S.OK) {f s x} (h : Is S s x) (hx : ∀ j, j < 30 → x j ∈ pieces) : ∀ n, Is S (steps S f n s) fun j => rep f n (x j)
  | 0 => h
  | n + 1 => by
    have ih := Is.steps H h hx n (f := f)
    obtain ⟨a, b, c⟩ := step_ok H (f := f) ih.valid ih.small
    refine ⟨a, b, fun j hj => ?_⟩
    rw [GearCube.steps, c j hj, ih.eq j hj]
    exact (core_facts f _ (rep_mem (hx j hj) n)).1.symm
theorem Is.turn {S : Setup} (H : S.OK) {m s x} (h : Is S s x) (hx : ∀ j, j < 30 → x j ∈ pieces) : Is S (turn S m s) fun j => act m (x j) := by
  have := Is.steps H h hx (f := m.face) (m.amount % 4)
  exact ⟨this.valid, this.small, fun j hj => (this.eq j hj).trans (core_rep_mod (hx j hj) _)⟩
theorem Is.run {S : Setup} (H : S.OK) {w s x} (h : Is S s x) (hx : ∀ j, j < 30 → x j ∈ pieces) : Is S (run S s w) fun j => go w (x j) := by
  induction w generalizing s x with
  | nil => exact h
  | cons m w ih => exact ih (Is.turn H h hx) fun j hj => act_mem (hx j hj)

theorem C_small : ∀ j, j < 30 → C (if j < 8 then (List.range 8).getD j 0 else if j < 16 then 8 + (List.range 8).getD (j - 8) 0 else 16 + (List.range 14).getD (j - 16) 0) = C j := by decide
theorem range_small : ∀ j, j < 30 → (if j < 8 then (List.range 8).getD j 0 else if j < 16 then 8 + (List.range 8).getD (j - 8) 0 else 16 + (List.range 14).getD (j - 16) 0) = j := by decide
theorem start_is {S : Setup} (H : S.OK) : Is S S.start C := by
  have h := H.start
  simp only [Setup.startOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  have key : ∀ j, j < 30 → look S S.start j = j := by
    intro j hj
    unfold look; rw [c, d, e]; exact range_small j hj
  exact ⟨⟨a, b⟩, fun j hj => by rw [key j hj]; omega, fun j hj => by rw [key j hj, (C_mem j hj).2]⟩
theorem run_is {S : Setup} (H : S.OK) (w) : Is S (run S S.start w) fun j => go w (C j) := Is.run H (start_is H) fun j hj => (C_mem j hj).1

theorem run_append {S : Setup} : ∀ {u v s}, run S s (u ++ v) = run S (run S s u) v
  | [], _, _ => rfl
  | _ :: u, _, _ => run_append (u := u)

theorem C_inj : ∀ i, i < 30 → ∀ j, j < 30 → C i = C j → i = j := by decide
theorem range_facts : ∀ n, n < 15 → (List.range n).length = n ∧ ∀ j, j < n → (List.range n)[j]? = some j := by decide
theorem list_eq_range {l : List Nat} {n} (hn : n < 15) (hl : l.length = n) (h : ∀ j, j < n → l.getD j 0 = j) : l = List.range n := by
  obtain ⟨r1, r2⟩ := range_facts n hn
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · have := h j hj
    rw [r2 j hj, List.getElem?_eq_getElem (by omega)]
    rw [List.getD_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact congrArg some this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
/-- If a sequence brings everything back, the tables say so too. -/
theorem solved_run {S : Setup} (H : S.OK) {w} (h : ∀ p ∈ pieces, go w p = p) : run S S.start w = S.start := by
  have I := run_is H w
  generalize run S S.start w = s at I
  have e : ∀ j, j < 30 → look S s j = j := by
    intro j hj
    have := I.eq j hj
    rw [h _ (C_mem j hj).1, (C_mem j hj).2] at this
    refine C_inj _ ?_ j hj this
    have := I.small j hj; omega
  have hr := I.valid.1
  have G := H.gear .F s.i I.valid.2
  have K := H.corner .F (s.r % 20160) (Nat.mod_lt _ (by decide))
  have Z := H.rest .F (s.r / 20160) (by omega)
  simp only [Setup.gearOK, Setup.cornerOK, Setup.restOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allBelow_iff] at G K Z
  have U := H.unique
  simp only [Setup.uniqueOK, Bool.and_eq_true, allBelow_iff, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at U
  have u1 := (U.1.1 s.i I.valid.2).resolve_left (not_not_intro (list_eq_range (by decide) G.1.2 fun j hj => by
    have := e (8 + j) (by omega)
    unfold look at this
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this; omega))
  have u2 := (U.1.2 (s.r % 20160) (Nat.mod_lt _ (by decide)) (S.odd s.i) G.2).resolve_left (not_not_intro (list_eq_range (by decide) (K.2 _ G.2).2 fun j hj => by
    have := e j (by omega)
    unfold look at this
    rw [if_pos hj] at this; exact this))
  have u3 := (U.2 (s.r / 20160) (by omega)).resolve_left (not_not_intro (list_eq_range (by decide) Z.2 fun j hj => by
    have := e (16 + j) (by omega)
    unfold look at this
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this; omega))
  obtain ⟨r, i⟩ := s
  simp only at u1 u2 u3
  have : r = S.start.r := by omega
  rw [this, u1]

/-! ## Equal indices mean equal positions up to twists -/

theorem core_shift : ∀ p ∈ pieces, p.kind = .edge ∧ core p = p ∨ p.kind ≠ .edge ∧ core p = cub p ∧ cub p ∈ pieces ∧ p = shift p.t (cub p) := by decide

theorem same_of_run {S : Setup} (H : S.OK) {g h} (hg : Legal g) (e : run S S.start g = run S S.start h) : SameUntwisted g h := by
  have E : ∀ p ∈ pieces, core (go g p) = core (go h p) := by
    intro p hp
    obtain ⟨m, i, j, hj, e2⟩ := core_mem p hp
    have a := (run_is H g).eq j hj
    have b := (run_is H h).eq j hj
    rw [e, b] at a
    have c : ∀ w, core (go w p) = core (go w (C j)) := core_go hp (C_mem j hj).1 (by rw [e2, i])
    rw [c, c]; exact a.symm
  refine ⟨fun q => (go h (go (neg g) q)).t, fun p hp => ?_⟩
  have mq := go_mem g hp
  have mh := go_mem h hp
  rcases core_shift _ mq with ⟨k, c⟩ | ⟨k, c, m, s⟩
  · rw [tw_edge k]
    have kh : (go h p).kind = .edge := by rw [go_kind] at k ⊢; exact k
    have := E p hp
    rcases core_shift _ mh with ⟨_, c2⟩ | ⟨k2, _⟩
    · rw [c, c2] at this; exact this.symm
    · exact absurd kh k2
  · have back : go (neg g) (go g p) = p := go_neg hg hp
    have m0 : go (neg g) (cub (go g p)) ∈ pieces := go_mem _ m
    have e1 : p = shift (go g p).t (go (neg g) (cub (go g p))) := by
      rw [← go_shift _ m, ← s, back]
    have e2 : go h p = shift (go g p).t (go h (go (neg g) (cub (go g p)))) := by
      rw [← go_shift _ m0, ← e1]
    have mh0 := go_mem h m0
    have kh : (go h p).kind ≠ .edge := by rw [go_kind] at k ⊢; exact k
    have c0 : cub (go h (go (neg g) (cub (go g p)))) = cub (go g p) := by
      have : cub (go h p) = cub (go h (go (neg g) (cub (go g p)))) := by rw [e2, cub_shift]
      rw [← this]
      rcases core_shift _ mh with ⟨k2, _⟩ | ⟨_, c2, _⟩
      · exact absurd k2 kh
      · rw [← c2, ← c, E p hp]
    rcases core_shift _ mh0 with ⟨k2, _⟩ | ⟨_, _, _, s2⟩
    · rw [e2, shift_kind] at kh; exact absurd k2 kh
    · rw [c0] at s2
      rw [e2, s2, shift_add]
      unfold tw
      conv => rhs; rw [s]
      rw [shift_add, cub_shift]
      have : cub (cub (go g p)) = cub (go g p) := rfl
      rw [this, Nat.add_comm]

end GearCube
