import GearCube.Span
/-! # If the search for "at most 18" succeeds, every position can be solved in 18 moves -/
namespace GearCube
variable {S : Setup}

/-- All positions of a level can be solved in `n` moves. -/
def Level.Good (S : Setup) (n : Nat) (A : Level) : Prop := ∀ s, Valid s → Has A s → GearCube.Good S n s

theorem Good.mono {n k s} (h : Good S n s) (hk : n ≤ k) : Good S k s := fun g a b => full_mono (h g a b) hk

theorem run_single (f a s) : run S s [⟨f, a⟩] = steps S f (a % 4) s := rfl

theorem spread_good (H : S.OK) {n A} (h : Level.Good S n A) : Level.Good S (n + 1) (spread S A) := by
  intro s v hs
  obtain ⟨f, k, t, hk, vt, ht, e⟩ := (spread_iff H A v).1 hs
  have gt := h t vt ht
  cases k with
  | zero => rw [← show t = s from e]; exact gt.mono (Nat.le_succ _)
  | succ k =>
    intro g hg hr
    have ho : order f % 4 = 0 ∧ 4 ≤ order f := by cases f <;> decide
    have lu : Legal [⟨f, order f - (k + 1)⟩] := fun m hm => by
      rw [List.mem_singleton.1 hm]; show 1 ≤ order f - (k + 1) ∧ order f - (k + 1) < order f; omega
    have lg : Legal (g ++ [⟨f, order f - (k + 1)⟩]) := fun m hm => (List.mem_append.1 hm).elim (hg m) (lu m)
    have e1 : run S S.start (g ++ [⟨f, order f - (k + 1)⟩]) = t := by
      rw [run_append, hr, run_single, ← e, ← steps_add, show (order f - (k + 1)) % 4 + (k + 1) = 4 by omega]
      exact steps_four H vt
    have f1 := full_step (m := ⟨f, k + 1⟩) (gt _ lg e1) (by show 1 ≤ k + 1 ∧ k + 1 < order f; omega)
    have e2 : run S S.start ((g ++ [⟨f, order f - (k + 1)⟩]) ++ [⟨f, k + 1⟩]) = s := by
      rw [run_append, e1, run_single, Nat.mod_eq_of_lt (by omega)]; exact e
    refine full_same f1 (same_of_run H ?_ (e2.trans hr.symm))
    intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact lg m hm
    · rw [List.mem_singleton.1 hm]; show 1 ≤ k + 1 ∧ k + 1 < order f; omega

/-! ## Marks in a byte array -/

def bit (B : ByteArray) (n : Nat) : Bool := (B.get! (n / 8)).toNat.testBit (n % 8)
def unnum (n : Nat) : St := ⟨n / 40320, n % 40320⟩
theorem unnum_num {s} (v : Valid s) : unnum s.num = s := by
  have := v.2
  unfold unnum St.num
  rw [show (s.r * 40320 + s.i) / 40320 = s.r by omega, show (s.r * 40320 + s.i) % 40320 = s.i by omega]
def Marks (S : Setup) (n : Nat) (B : ByteArray) : Prop := ∀ k, bit B k = true → Good S n (unnum k)

theorem get_set (B : ByteArray) (i j : Nat) (b : UInt8) : (B.set! i b).get! j = b ∨ (B.set! i b).get! j = B.get! j := by
  obtain ⟨a⟩ := B
  show (a.setD i b).getD j default = b ∨ (a.setD i b).getD j default = a.getD j default
  unfold Array.setD
  split
  · next h =>
    unfold Array.getD
    by_cases hj : j < a.size
    · rw [dif_pos (by simpa using hj), dif_pos hj]
      have := Array.get_set a ⟨i, h⟩ j hj b
      show (a.set ⟨i, h⟩ b)[j]'_ = b ∨ (a.set ⟨i, h⟩ b)[j]'_ = a[j]
      rw [this]; split
      · exact .inl rfl
      · exact .inr rfl
    · rw [dif_neg (by simpa using hj), dif_neg hj]; exact .inr rfl
  · exact .inr rfl
theorem get_set_ne (B : ByteArray) {i j : Nat} (b : UInt8) (h : i ≠ j) : (B.set! i b).get! j = B.get! j := by
  obtain ⟨a⟩ := B
  show (a.setD i b).getD j default = a.getD j default
  unfold Array.setD
  split
  · next hi =>
    unfold Array.getD
    by_cases hj : j < a.size
    · rw [dif_pos (by simpa using hj), dif_pos hj]
      exact Array.get_set_ne a ⟨i, hi⟩ b hj h
    · rw [dif_neg (by simpa using hj), dif_neg hj]
  · rfl

theorem mark_bit {B n k} (h : bit (mark B n) k = true) : bit B k = true ∨ k = n := by
  unfold bit mark at h
  by_cases e : n / 8 = k / 8
  · rcases get_set B (n / 8) (k / 8) ((B.get! (n / 8)).toNat ||| 1 <<< (n % 8)).toUInt8 with g | g
    · rw [g] at h
      have : ((B.get! (n / 8)).toNat ||| 1 <<< (n % 8)).toUInt8.toNat = ((B.get! (n / 8)).toNat ||| 1 <<< (n % 8)) % 256 := rfl
      rw [this, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.2 with h | h
      · left; unfold bit; rw [← e]; exact h
      · right
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.1 h.2
        omega
    · rw [g] at h; exact .inl h
  · rw [get_set_ne B _ e] at h; exact .inl h

theorem foldl_inv {α β} {P : β → Prop} {f : β → α → β} : ∀ (l : List α) (b), P b → (∀ b, ∀ a ∈ l, P b → P (f b a)) → P (l.foldl f b)
  | [], _, h, _ => h
  | a :: l, b, h, hf => foldl_inv l (f b a) (hf b a (List.mem_cons_self _ _) h) fun b x hx => hf b x (List.mem_cons_of_mem _ hx)

theorem markAll_marks {n B} {l : Array Nat} (h : Marks S n B) (hl : ∀ k ∈ l.data, Good S n (unnum k)) : Marks S n (markAll B l) := by
  unfold markAll
  rw [Array.foldl_eq_foldl_data]
  refine foldl_inv _ _ h fun B a ha hB k hk => ?_
  rcases mark_bit hk with hk | rfl
  · exact hB k hk
  · exact hl _ ha

theorem push_get (B : ByteArray) (j) (h : B.get! j = 0) : (B.push 0).get! j = 0 := by
  obtain ⟨a⟩ := B
  have h : a.getD j default = 0 := h
  show (a.push 0).getD j default = 0
  unfold Array.getD at h ⊢
  by_cases hj : j < a.size
  · rw [dif_pos hj] at h
    rw [dif_pos (by rw [Array.size_push]; omega)]
    exact (Array.get_push_lt a 0 j hj).trans h
  · split
    · next h2 =>
      have : j = a.size := by rw [Array.size_push] at h2; omega
      subst this; exact Array.get_push_eq a 0
    · rfl
theorem zeros_get : ∀ n B, (∀ j, B.get! j = 0) → ∀ j, (zeros n B).get! j = 0
  | 0, _, h, j => h j
  | n + 1, _, h, j => zeros_get n _ (fun j => push_get _ j (h j)) j
theorem zeros_marks {n b} : Marks S n (zeros b ByteArray.empty) := by
  intro k h
  unfold bit at h
  rw [zeros_get b _ (fun j => by show (#[] : Array UInt8).getD j default = 0; rfl)] at h
  rw [show (0 : UInt8).toNat = 0 from rfl, Nat.zero_testBit] at h; cases h

/-! ## Seeds -/

theorem leaf_valid (H : S.OK) {w s} (h : s ∈ leaf S w) : Valid s := by
  unfold leaf at h
  split at h
  · rcases List.mem_cons.1 h with rfl | h
    · exact (run_is H _).valid
    · rw [List.mem_singleton.1 h]; exact (run_is H _).valid
  · cases h

def AllGood (S : Setup) (n : Nat) (l : Array Nat) : Prop := ∀ k ∈ l.data, Good S n (unnum k)
theorem keep_good (H : S.OK) {n m} (p) (h : AllGood S n m) : AllGood S n (keep S n m p) := by
  unfold keep
  split
  · next hl =>
    refine foldl_inv (P := AllGood S n) _ _ h fun m s hs hm k hk => ?_
    rw [Array.push_data, List.mem_append] at hk
    rcases hk with hk | hk
    · exact hm k hk
    · rw [List.mem_singleton.1 hk, unnum_num (leaf_valid H hs)]
      exact (leaf_sound H hs).mono (by rw [List.length_reverse]; exact hl)
  · exact h
theorem chunkFrom_good (H : S.OK) (G n k) : ∀ c x m, AllGood S n m → AllGood S n (chunkFrom G S n k c x m)
  | 0, _, _, h => h
  | c + 1, x, m, h => by
    unfold chunkFrom
    refine chunkFrom_good H G n k c _ _ ?_
    rw [Array.foldl_eq_foldl_data]
    exact foldl_inv _ _ h fun m p _ hm => keep_good H p hm
theorem seeds_marks (H : S.OK) (G n k c) : ∀ b B, Marks S n B → Marks S n (seeds G S n k c b B)
  | 0, _, h => h
  | b + 1, B, h => by
    unfold seeds
    refine seeds_marks H G n k c b _ ?_
    refine foldl_inv _ _ h fun B t ht hB => markAll_marks hB ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
    exact chunkFrom_good H G n k c _ _ fun _ hk => by cases hk

/-! ## From bytes to rows, and the end -/

theorem byte_lt (x : UInt8) {i} (h : x.toNat.testBit i = true) : i < 8 := by
  apply Nat.lt_of_not_le
  intro h2
  rw [Nat.testBit_lt_two_pow (x := x.toNat) (Nat.lt_of_lt_of_le x.val.isLt (show 2 ^ 8 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) h2))] at h
  cases h
theorem bytes_bit (B) : ∀ fuel lo n i, (bytesToNat B fuel lo n).testBit i = true → bit B (8 * lo + i) = true := by
  have base : ∀ lo i, (B.get! lo).toNat.testBit i = true → bit B (8 * lo + i) = true := by
    intro lo i h
    have := byte_lt _ h
    unfold bit
    rw [show (8 * lo + i) / 8 = lo by omega, show (8 * lo + i) % 8 = i by omega]; exact h
  intro fuel
  induction fuel with
  | zero => exact fun lo _ i h => base lo i h
  | succ fuel ih =>
    intro lo n i h
    unfold bytesToNat at h
    split at h
    · exact base lo i h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih _ _ _ h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        have := ih _ _ _ h.2
        rwa [show 8 * (lo + n / 2) + (i - 8 * (n / 2)) = 8 * lo + i by omega] at this
theorem toLevel_good {n B} (h : Marks S n B) : Level.Good S n (toLevel B) := by
  intro s v hs
  unfold Has toLevel at hs
  rw [rowOf_build _ v.1] at hs
  have := h _ (bytes_bit B _ _ _ _ hs)
  rwa [show 8 * (5040 * s.r) + s.i = s.num by unfold St.num; omega, unnum_num v] at this

theorem addWords_good (H : S.OK) {n A} (h : Level.Good S n A) (ws) : Level.Good S n (addWords S n A ws) := by
  intro s v hs
  unfold Has addWords at hs
  rw [rowOf_build _ v.1] at hs
  let P : Nat → Prop := fun x => ∀ i, i < 40320 → x.testBit i = true → Good S n ⟨s.r, i⟩
  suffices P _ from this s.i v.2 hs
  refine foldl_inv (P := P) _ _ (fun i hi hb => h ⟨s.r, i⟩ ⟨v.1, hi⟩ hb) fun x t ht hx => ?_
  split
  · next e =>
    intro i hi hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact hx i hi hb
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.1 hb.2
      obtain ⟨w, hw, ht⟩ := List.mem_bind.1 ht
      have hl := of_decide_eq_true (List.mem_filter.1 hw).2
      rw [← e, show i = t.i by omega]
      exact (leaf_sound H ht).mono hl
  · exact hx

theorem mem_range24 : ∀ z, z < 24 → z ∈ List.range 24 := by decide
theorem isFull_has {A} (h : isFull A = true) {s} (v : Valid s) : Has A s := by
  unfold isFull at h
  rw [List.all_eq_true] at h
  have := h _ (List.mem_map.2 ⟨s.r / 20160, mem_range24 _ (by have := v.1; omega), rfl⟩)
  have t : allBelow 20160 (fun k => rowOf A (20160 * (s.r / 20160) + k) == 2 ^ 40320 - 1) = true := this
  have := allBelow_iff.1 t (s.r % 20160) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, beq_iff_eq] at this
  unfold Has
  rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true v.2

/-- **If the tables are right and the search says yes, 18 moves are always enough.** -/
theorem at_most_18_of_search (hS : S.ok = true) {G k count batches bytes more}
    (h : upperSearch S G k count batches bytes more = true) : ∀ g, Legal g → Solvable 18 g := by
  have H := S.ok_iff hS
  intro g hg
  have good := addWords_good H (spread_good H (spread_good H (spread_good H (spread_good H
    (toLevel_good (seeds_marks H G 14 k count batches _ (zeros_marks (b := bytes)))))))) more
  obtain ⟨s, h1, h2, h3⟩ := good _ (run_is H g).valid (isFull_has h (run_is H g).valid) g hg rfl (fun _ => 0)
  exact ⟨s, h1, h2, fun p hp => by have := h3 p hp; rwa [tw_zero (v := fun _ => 0) (go_mem g hp) rfl] at this⟩

end GearCube
