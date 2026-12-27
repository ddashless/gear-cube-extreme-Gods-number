import GearCube.Upper
import GearCube.Lower
import GearCube.Words
/-!
# God's number of the Gear Cube Extreme is 18

No search result is assumed.  Three programs written in Lean are run as compiled code by `native_decide`:
a check of the tables, the search for "at most 18", and the search for "at least 18".
The other files prove, with Lean's kernel alone, that these programs are right.
-/
namespace GearCube

theorem tables_checked : setup.ok = true := by native_decide
theorem upper_search : upperSearch setup gen 9 20000 25 2438553600 (readWords moreWords) = true := by native_decide
theorem lower_search : lowerSearch setup hard = true := by native_decide

/-- **Every position can be solved in 18 moves, and one position needs all 18.** -/
theorem gods_number_18 : GodsNumberIs 18 :=
  ⟨at_most_18_of_search tables_checked upper_search, hard, neg_legal hardSolution_legal,
    at_least_18_of_search tables_checked (neg_legal hardSolution_legal) lower_search⟩

end GearCube
#print axioms GearCube.at_most_18_of_search
#print axioms GearCube.at_least_18_of_search
#print axioms GearCube.gods_number_18
