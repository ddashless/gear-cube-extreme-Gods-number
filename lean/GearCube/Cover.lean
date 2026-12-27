import GearCube.Twist
/-! # God's number of the Gear Cube Extreme, from two computed facts -/
namespace GearCube

/-- All gear twists of the position made by `g` can be solved in `n` moves. -/
def Full (n : Nat) (g : List Move) : Prop := ∀ v : Pt → Nat, ∃ s, Legal s ∧ s.length ≤ n ∧
  ∀ p ∈ pieces, go s (tw v (go g p)) = p

/-- The test our programs run on one position.  For every twist `v` there is a sequence `s` that solves the
position up to twists, and the twist left over is a combination of the vectors of the side turns of `s`. -/
def Test (n : Nat) (g : List Move) : Prop := ∀ v : Pt → Nat, ∃ s cs, Legal s ∧ s.length ≤ n ∧
  ∀ p ∈ pieces, go s (tw (comb s cs) (tw v (go g p))) = p

/-- `h` and `g` make the same position except for gear twists. -/
def SameUntwisted (g h : List Move) : Prop := ∃ v, ∀ p ∈ pieces, go h p = tw v (go g p)

theorem test_full {n g} (h : Test n g) : Full n g := by
  intro v
  obtain ⟨s, cs, h1, h2, h3⟩ := h v
  obtain ⟨b1, b2⟩ := bendAll_legal cs h1
  exact ⟨_, b1, Nat.le_trans b2 h2, fun p hp => by rw [bendAll_go s cs (tw_mem (go_mem g hp))]; exact h3 p hp⟩

theorem full_mono {n k g} (h : Full n g) (hk : n ≤ k) : Full k g := fun v => by
  obtain ⟨s, h1, h2, h3⟩ := h v; exact ⟨s, h1, Nat.le_trans h2 hk, h3⟩

theorem full_same {n g h} (hf : Full n g) (e : SameUntwisted g h) : Full n h := by
  obtain ⟨u, hu⟩ := e
  intro v
  obtain ⟨s, h1, h2, h3⟩ := hf (fun q => v q + u q)
  exact ⟨s, h1, h2, fun p hp => by rw [hu p hp, tw_tw]; exact h3 p hp⟩

/-- One more move costs one more move. -/
theorem full_step {n g m} (hf : Full n g) (hm : 1 ≤ m.amount ∧ m.amount < order m.face) : Full (n + 1) (g ++ [m]) := by
  intro v
  obtain ⟨s, h1, h2, h3⟩ := hf (pull v [m])
  have hl : Legal [m] := fun x hx => by rw [List.mem_singleton.1 hx]; exact hm
  refine ⟨m.neg :: s, fun x hx => ?_, Nat.succ_le_succ h2, fun p hp => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact neg_legal hl _ (by simp [neg])
    · exact h1 x hx
  · have hq := go_mem g hp
    rw [go_append, tw_go hq]
    show go s (act m.neg (act m (tw (pull v [m]) (go g p)))) = p
    rw [act_neg hm.2 (tw_mem hq)]; exact h3 p hp

/-- The inverse position is as easy. -/
theorem full_neg {n g} (hf : Full n g) (hg : Legal g) : Full n (neg g) := by
  intro v
  obtain ⟨s, h1, h2, h3⟩ := hf (fun q => 2 * pull v (neg g) q)
  refine ⟨neg s, neg_legal h1, by rw [neg_length]; exact h2, fun p hp => ?_⟩
  have hq : tw v (go (neg g) p) ∈ pieces := tw_mem (go_mem _ hp)
  have e : go g (tw v (go (neg g) p)) = tw (pull v (neg g)) p := by
    rw [tw_go hp, go_neg' hg (tw_mem hp)]
  have e2 := h3 _ hq
  have m1 : tw (fun q => 2 * pull v (neg g) q) (go g (tw v (go (neg g) p))) ∈ pieces := tw_mem (go_mem _ hq)
  have e3 := go_neg h1 m1
  rw [e2, e, tw_tw] at e3
  rw [e3]
  exact tw_zero hp (by show (2 * pull v (neg g) (cub p) + pull v (neg g) (cub p)) % 3 = 0; omega)

/-- How our programs cover positions: test some directly, then pass the result on to inverses and neighbours. -/
inductive Covered : Nat → List Move → Prop
  | test {n g} : Test n g → Covered n g
  | wait {n k g} : Covered n g → n ≤ k → Covered k g
  | same {n g h} : Covered n g → SameUntwisted g h → Covered n h
  | inverse {n g} : Covered n g → Legal g → Covered n (neg g)
  | neighbour {n g m} : Covered n g → 1 ≤ m.amount ∧ m.amount < order m.face → Covered (n + 1) (g ++ [m])

theorem covered_full {n g} (h : Covered n g) : Full n g := by
  induction h with
  | test h => exact test_full h
  | wait _ hk ih => exact full_mono ih hk
  | same _ e ih => exact full_same ih e
  | inverse _ hg ih => exact full_neg ih hg
  | neighbour _ hm ih => exact full_step ih hm

/-- **Covering is enough**: if a position is covered at `n`, it can be solved in `n` moves, whatever its twists. -/
theorem covered_solvable {n g} (h : Covered n g) : Solvable n g := by
  obtain ⟨s, h1, h2, h3⟩ := covered_full h (fun _ => 0)
  exact ⟨s, h1, h2, fun p hp => by have := h3 p hp; rwa [tw_zero (v := fun _ => 0) (go_mem g hp) rfl] at this⟩

/-- `U R2 D F D3 R10 U3 F9 D3 R3 D F2 D F5 U3 F3 D2 R` solves the hard position. -/
def hardSolution : List Move :=
  [⟨.U,1⟩, ⟨.R,2⟩, ⟨.D,1⟩, ⟨.F,1⟩, ⟨.D,3⟩, ⟨.R,10⟩, ⟨.U,3⟩, ⟨.F,9⟩, ⟨.D,3⟩, ⟨.R,3⟩, ⟨.D,1⟩, ⟨.F,2⟩, ⟨.D,1⟩, ⟨.F,5⟩, ⟨.U,3⟩, ⟨.F,3⟩, ⟨.D,2⟩, ⟨.R,1⟩]
def hard : List Move := neg hardSolution

theorem hardSolution_legal : Legal hardSolution := by unfold Legal; decide
/-- The hard position can be solved in 18 moves. -/
theorem hard_in_18 : Solvable 18 hard :=
  ⟨hardSolution, hardSolution_legal, by decide, fun _ hp => go_neg' hardSolution_legal hp⟩

end GearCube
