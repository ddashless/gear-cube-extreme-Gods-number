import GearCube.Index
/-! # Turning whole rows at once -/
namespace GearCube

theorem testBit_swapBits (x) {st : Nat × Nat} (h : st.2 &&& (st.2 <<< st.1) = 0) (j) :
    (swapBits x st).testBit j = x.testBit (swapFrom st j) := by
  obtain ⟨s, m⟩ := st
  have d : ∀ i, (m.testBit i && (decide (i ≥ s) && m.testBit (i - s))) = false := by
    intro i
    have := congrArg (·.testBit i) h
    simpa only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] using this
  have dj := d j
  unfold swapBits swapFrom
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases a : m.testBit j = true
  · rw [a, Bool.true_and] at dj
    rw [if_pos a, a, Nat.add_comm s j]
    by_cases c : s ≤ j
    · rw [decide_eq_true c, Bool.true_and] at dj
      rw [dj]; cases x.testBit j <;> cases x.testBit (j + s) <;> simp
    · rw [decide_eq_false (show ¬ j ≥ s from c)]; cases x.testBit j <;> cases x.testBit (j + s) <;> rfl
  · rw [if_neg a, (Bool.not_eq_true _).mp a]
    by_cases c : s ≤ j
    · by_cases b : m.testBit (j - s) = true
      · rw [b, decide_eq_true c, Nat.add_sub_cancel' c]
        cases x.testBit j <;> cases h2 : x.testBit (j - s) <;> simp [h2]
      · rw [(Bool.not_eq_true _).mp b]; simp
    · rw [decide_eq_false c]; simp

theorem testBit_network : ∀ (l : List (Nat × Nat)) (x j), (l.all fun st => st.2 &&& (st.2 <<< st.1) == 0) = true →
    (network l x).testBit j = x.testBit (networkFrom l j)
  | [], _, _, _ => rfl
  | st :: l, x, j, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    show (network l (swapBits x st)).testBit j = _
    rw [testBit_network l _ j h.2, testBit_swapBits x h.1]; rfl

def Has (A : Level) (s : St) : Prop := (rowOf A s.r).testBit s.i = true

variable {S : Setup}

theorem net_back (H : S.OK) (f x) {i} (hi : i < 40320) : ∃ i', i' < 40320 ∧ S.gearT f i' = i ∧ (S.net f x).testBit i = x.testBit i' := by
  have h := H.net f i hi
  simp only [Setup.netOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨_, h.1.1, h.1.2, testBit_network _ _ _ (H.masks f)⟩
theorem net_forth (H : S.OK) (f x) {i} (hi : i < 40320) : (S.net f x).testBit (S.gearT f i) = x.testBit i := by
  have h := H.net f i hi
  simp only [Setup.netOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold Setup.net
  rw [testBit_network _ _ _ (H.masks f), h.2]

theorem row_facts (H : S.OK) (f) {r} (hr : r < 483840) : S.rowT f (S.back f r) = r ∧ S.back f r < 483840 ∧
    S.rowT f (S.rowT f (S.rowT f (S.rowT f r))) = r := by
  have h := H.row f r hr
  simp only [Setup.rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.2, h.2, h.1.1.2⟩
theorem step_valid (H : S.OK) {f s} (h : Valid s) : Valid (step S f s) := by
  have G := H.gear f s.i h.2
  have K := H.corner f (s.r % 20160) (Nat.mod_lt _ (by decide))
  have Z := H.rest f (s.r / 20160) (by have := h.1; omega)
  have R := H.row f s.r h.1
  simp only [Setup.gearOK, Setup.cornerOK, Setup.restOK, Setup.rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at G K Z R
  refine ⟨?_, G.1.1.1.1.1⟩
  show S.rowT f s.r < _
  rw [R.1.1.1]; have := K.1; have := Z.1.1; omega
theorem back_row (H : S.OK) (f) {r} (hr : r < 483840) : S.back f (S.rowT f r) = r := by
  have v : S.rowT f r < 483840 := (step_valid H (f := f) (s := ⟨r, 0⟩) ⟨hr, (by decide : 0 < 40320)⟩).1
  have h := row_facts H f v
  have e : ∀ {a}, a < 483840 → S.rowT f (S.rowT f (S.rowT f (S.rowT f a))) = a := fun ha => (row_facts H f ha).2.2
  rw [← e h.2.1]
  have : S.rowT f (S.back f (S.rowT f r)) = S.rowT f r := h.1
  rw [this, e hr]
theorem steps_valid (H : S.OK) {f s} (h : Valid s) : ∀ n, Valid (steps S f n s)
  | 0 => h
  | n + 1 => step_valid H (steps_valid H h n)
theorem steps_add (f s i) : ∀ n, steps S f (n + i) s = steps S f n (steps S f i s)
  | 0 => by rw [Nat.zero_add]; rfl
  | n + 1 => by rw [Nat.add_right_comm, steps, steps_add f s i n, steps]
theorem steps_four (H : S.OK) {f s} (h : Valid s) : steps S f 4 s = s := by
  have G := H.gear f s.i h.2
  simp only [Setup.gearOK, Bool.and_eq_true, beq_iff_eq] at G
  show (⟨S.rowT f (S.rowT f (S.rowT f (S.rowT f s.r))), S.gearT f (S.gearT f (S.gearT f (S.gearT f s.i)))⟩ : St) = s
  rw [(row_facts H f h.1).2.2, G.1.1.2]

/-- `faceRow` written as a recursion. -/
def collect (S : Setup) (A : Level) (f : Face) : Nat → Nat → Nat
  | 0, r => rowOf A r
  | n + 1, r => S.net f (collect S A f n (S.back f r)) ||| rowOf A r
theorem faceRow_eq (A f r) : faceRow S A f r = collect S A f 3 r := rfl

theorem collect_sound (H : S.OK) (A f) : ∀ n {s}, Valid s → (collect S A f n s.r).testBit s.i = true →
    ∃ k t, k ≤ n ∧ Valid t ∧ Has A t ∧ steps S f k t = s
  | 0, s, v, h => ⟨0, s, Nat.le_refl _, v, h, rfl⟩
  | n + 1, s, v, h => by
    rw [collect, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i', a, b, c⟩ := net_back H f (collect S A f n (S.back f s.r)) v.2
      rw [c] at h
      have rf := row_facts H f v.1
      obtain ⟨k, t, h1, h2, h3, h4⟩ := collect_sound H A f n (s := ⟨S.back f s.r, i'⟩) ⟨rf.2.1, a⟩ h
      refine ⟨k + 1, t, Nat.succ_le_succ h1, h2, h3, ?_⟩
      rw [steps, h4, step_eq, b]; simp only [rf.1]
    · exact ⟨0, s, Nat.zero_le _, v, h, rfl⟩
theorem collect_complete (H : S.OK) (A f) {t} (v : Valid t) (h : Has A t) : ∀ n k, k ≤ n →
    (collect S A f n (steps S f k t).r).testBit (steps S f k t).i = true
  | 0, 0, _ => h
  | n + 1, 0, _ => by rw [collect, Nat.testBit_or]; rw [show (rowOf A (steps S f 0 t).r).testBit (steps S f 0 t).i = true from h, Bool.or_true]
  | n + 1, k + 1, hk => by
    have ih := collect_complete H A f v h n k (Nat.le_of_succ_le_succ hk)
    have w := steps_valid H (f := f) v k
    rw [collect, Nat.testBit_or, steps, step_eq]
    simp only
    rw [back_row H f w.1, net_forth H f _ w.2, ih, Bool.true_or]

theorem range_get : ∀ z, (h : z < 24) → (List.range 24)[z]'(by simpa using h) = z := by decide
theorem rowOf_build (row : Nat → Nat) {r} (h : r < 483840) : rowOf (build row) r = row r := by
  have hz : r / 20160 < 24 := by omega
  have hk : r % 20160 < 20160 := Nat.mod_lt _ (by decide)
  have e : (build row).getD (r / 20160) #[] = Array.ofFn (n := 20160) fun k => row (20160 * (r / 20160) + k.val) := by
    generalize r / 20160 = z at hz
    unfold build Array.getD
    rw [dif_pos (by show z < List.length _; simpa using hz)]
    show List.get _ ⟨z, _⟩ = _
    simp only [List.get_eq_getElem, List.getElem_map, Task.spawn]
    rw [range_get z hz]
  unfold rowOf
  rw [e, Array.getD, dif_pos (by rw [Array.size_ofFn]; exact hk)]
  refine (Array.getElem_ofFn _ _ _).trans ?_
  show row (20160 * (r / 20160) + r % 20160) = row r
  rw [Nat.div_add_mod]

theorem spread_iff (H : S.OK) (A) {s} (v : Valid s) : Has (spread S A) s ↔ ∃ f k t, k ≤ 3 ∧ Valid t ∧ Has A t ∧ steps S f k t = s := by
  unfold Has spread
  rw [rowOf_build _ v.1, newRow]
  simp only [Nat.testBit_or, Bool.or_eq_true, faceRow_eq]
  constructor
  · rintro (((h | h) | h) | h) <;> exact ⟨_, collect_sound H A _ 3 v h⟩
  · rintro ⟨f, k, t, h1, h2, h3, rfl⟩
    have := collect_complete H A f h2 h3 3 k h1
    cases f
    · exact .inl (.inl (.inl this))
    · exact .inl (.inl (.inr this))
    · exact .inl (.inr this)
    · exact .inr this

end GearCube
