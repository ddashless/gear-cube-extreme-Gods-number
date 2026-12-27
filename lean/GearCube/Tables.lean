import GearCube.Defs
/-!
# Tables for the search

Nothing here is trusted.  `Index.lean` states what the tables have to satisfy, and that is checked by running code.

A position without its gear twists gets a row `r = 20160 z + k` and a bit `i < 40320`:
`z` numbers the 24 arrangements of centres and middle edges, `i` the arrangements of the 8 gear edges,
and `k` pairs of corner arrangements.  Corners and gears always have the same parity, so `i` says which of the pair it is.
-/
namespace GearCube

def core (p : Pt) : Pt := match p.kind with
  | .edge => p
  | _ => { p with t := 0 }

/-- Corners (codes 0 to 7), gears (8 to 15), and the rest (16 to 29). -/
def cores : List Pt :=
  (pieces.filter fun p => p.kind = .corner) ++ (pieces.filter fun p => p.kind = .gear ∧ p.t = 0) ++
  (pieces.filter fun p => p.kind = .centre ∨ p.kind = .edge)

/-- The first place of `x` in a list. -/
def place {α} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: l => if y = x then 0 else place x l + 1

def faces : List Face := [.F, .R, .U, .D]
def Face.num : Face → Nat
  | .F => 0
  | .R => 1
  | .U => 2
  | .D => 3

/-- Where the smallest turn of a face sends each code. -/
def codeMove (f : Face) : List Nat := cores.map fun p => place (core (small f p)) cores
/-- The same for gears alone, numbered 0 to 7. -/
def gearMove (f : Face) : List Nat := ((codeMove f).drop 8).take 8 |>.map (· - 8)
def cornerMove (f : Face) : List Nat := (codeMove f).take 8
def restMove (f : Face) : List Nat := (codeMove f).drop 16 |>.map (· - 16)

def through (m : List Nat) (l : List Nat) : List Nat := l.map fun x => m.getD x 0

def allPerms : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | l, n + 1 => l.bind fun x => (allPerms (l.filter (· ≠ x)) n).map (x :: ·)
def subsets : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: l, n + 1 => (subsets l n).map (x :: ·) ++ subsets l (n + 1)
def cycle4 (m : List Nat) : List Nat :=
  let a := ((List.range 8).find? fun x => m.getD x 0 ≠ x).getD 0
  let b := m.getD a 0
  let c := m.getD b 0
  [a, b, c, m.getD c 0]
def pack7 (l : List Nat) : Nat := (l.take 7).foldl (fun a x => 8 * a + x) 0
def isOdd (l : List Nat) : Bool :=
  ((List.range 8).foldl (fun n i => (List.range i).foldl (fun n j => if l.getD j 0 > l.getD i 0 then n + 1 else n) n) 0) % 2 = 1

/-- All gear arrangements: entry `j` is the place of gear `j`.  Turning the top or the bottom moves an
arrangement within its block of 4, which makes those turns cheap for a whole row. -/
def gearList : Array (List Nat) := Id.run do
  let u := cycle4 (gearMove .U)
  let d := cycle4 (gearMove .D)
  let half (c s : List Nat) : List (List (Nat × Nat)) :=
    (allPerms (s.drop 1) 3).bind fun q => (List.range 4).map fun t =>
      (s.head! :: q).enum.map fun (m, pc) => (pc, c.getD ((m + t) % 4) 0)
  let mut out := #[]
  for s in subsets (List.range 8) 4 do
    let top := half u s
    let bot := half d ((List.range 8).filter fun x => !s.contains x)
    for a in top do
      for b in bot do
        let ab := a ++ b
        out := out.push ((List.range 8).map fun j => (ab.lookup j).getD 0)
  return out

def cornerPairs (_ : Unit) : Array (List Nat) :=
  ((allPerms (List.range 8) 8).filter fun l => l.getD 0 0 < l.getD 1 0).toArray

structure Tables where
  gear : Array (List Nat)
  odd : Array Nat
  /-- `corner[2 k + b]`: the corner arrangement of pair `k` with parity `b`. -/
  corner : Array (List Nat)
  rest : Array (List Nat)
  /-- Tables of the smallest turns, one for each face. -/
  gearT : Array (Array Nat)
  cornerT : Array (Array Nat)
  restT : Array (Array Nat)
  /-- Rows: `rowT` forwards, `rowB` backwards. -/
  rowT : Array (Array Nat)
  rowB : Array (Array Nat)

def lookup7 (a : Array (List Nat)) : Array Nat := Id.run do
  let mut t := mkArray 2097152 0
  for i in [0:a.size] do
    t := t.set! (pack7 a[i]!) i
  return t

def restList (_ : Unit) : Array (List Nat) := Id.run do
  let mut out := #[List.range 14]
  for i in [0:24] do
    for f in faces do
      let l := through (restMove f) (out.getD i [])
      if !out.contains l then out := out.push l
  return out

def mkTables (_ : Unit) : Tables := Id.run do
  let gear := gearList
  let gi := lookup7 gear
  let odd := gear.map fun l => if isOdd l then 1 else 0
  let pairs := cornerPairs ()
  let swap (l : List Nat) := match l with | a :: b :: q => b :: a :: q | l => l
  let mut corner := #[]
  for l in pairs do
    corner := if isOdd l then corner.push (swap l) |>.push l else corner.push l |>.push (swap l)
  let ci := lookup7 corner
  let rest := restList ()
  let fs := faces.toArray
  let gearT := fs.map fun f => let m := gearMove f; gear.map fun l => gi.get! (pack7 (through m l))
  let cornerT := fs.map fun f => let m := cornerMove f; pairs.mapIdx fun k _ => ci.get! (pack7 (through m (corner.getD (2 * k.val) []))) / 2
  let restT := fs.map fun f => let m := restMove f; rest.map fun l => (rest.indexOf? (through m l)).elim 0 (·.val)
  let rowT := fs.mapIdx fun f _ => Id.run do
    let mut a := Array.mkEmpty 483840
    for z in [0:24] do
      for k in [0:20160] do
        a := a.push (20160 * (restT.get! f).get! z + (cornerT.get! f).get! k)
    return a
  let rowB := rowT.map fun a => Id.run do
    let mut b := mkArray 483840 0
    for r in [0:a.size] do
      b := b.set! a[r]! r
    return b
  return { gear, odd, corner, rest, gearT, cornerT, restT, rowT, rowB }

/-! ## Permuting the bits of a row by exchanges at a fixed distance -/

/-- Exchange bits `j` and `j + s` for every `j` in the mask. -/
def swapBits (x : Nat) (st : Nat × Nat) : Nat :=
  let t := ((x >>> st.1) ^^^ x) &&& st.2
  x ^^^ t ^^^ (t <<< st.1)
def network (l : List (Nat × Nat)) (x : Nat) : Nat := l.foldl swapBits x

def bitsToNat (a : Array Bool) (lo n : Nat) : Nat → Nat
  | 0 => if a.getD lo false then 1 else 0
  | fuel + 1 => if n ≤ 1 then (if a.getD lo false then 1 else 0) else
    let h := n / 2
    bitsToNat a lo h fuel + (bitsToNat a (lo + h) (n - h) fuel) <<< h

/-- Exchanges for one half turn step of blocks of 4 bits groups at distance `d`: bit group `t` goes to `t + 1` mod 4. -/
def cycleNet (perm : Array Nat) (d : Nat) : List (Nat × Nat) :=
  -- first `t ↦ 3 - t`, then `t ↦ -t`, which exchanges 1 and 3
  let pow (j : Nat) := j / d % 4
  let m (p : Nat → Bool) := bitsToNat ((Array.range perm.size).map p) 0 perm.size 40
  [(3 * d, m fun j => pow j = 0), (d, m fun j => pow j = 1), (2 * d, m fun j => pow j = 1)]

/-- Find exchanges for any permutation of `2 ^ n` bits: at distance `2^(n-1)`, then both halves, then `2^(n-1)` again.
`masks[t]` collects the exchanges of layer `t`; `base` is the block being handled. -/
def route : (n t : Nat) → (last base : Nat) → Array Nat → Array (Array Bool) → Array (Array Bool)
  | 0, _, _, _, _, ms => ms
  | 1, t, _, base, p, ms => if p.get! 0 = 1 then ms.modify t (·.set! base true) else ms
  | n + 2, t, last, base, p, ms => Id.run do
    let h := 2 ^ (n + 1)
    let sz := 2 * h
    let mut inv := mkArray sz 0
    for i in [0:sz] do inv := inv.set! (p.get! i) i
    -- side[i]: which half input i goes to
    let mut side := mkArray sz 2
    for i0 in [0:h] do
      if side.get! i0 = 2 then
        let mut i := i0
        let mut s := 0
        for _ in [0:sz] do
          if side.get! i ≠ 2 then break
          side := side.set! i s
          let o := p.get! i
          let o' := if o < h then o + h else o - h
          let i' := inv.get! o'
          side := side.set! i' (1 - s)
          i := if i' < h then i' + h else i' - h
    let mut ms := ms
    let mut lo := mkArray h 0
    let mut hi := mkArray h 0
    for i in [0:sz] do
      let s := side.get! i
      let o := p.get! i
      if i < h && s = 1 then ms := ms.modify t (·.set! (base + i) true)
      if s = 0 then lo := lo.set! (i % h) (o % h) else hi := hi.set! (i % h) (o % h)
      if s = 0 && o ≥ h then ms := ms.modify last (·.set! (base + o % h) true)
    ms := route (n + 1) (t + 1) (last - 1) base lo ms
    return route (n + 1) (t + 1) (last - 1) (base + h) hi ms

def routeNet (perm : Array Nat) : List (Nat × Nat) :=
  let p := perm ++ (Array.range 65536).extract perm.size 65536
  let ms := route 16 0 30 0 p (mkArray 31 (mkArray 65536 false))
  (List.range 31).map fun t => (2 ^ (if t ≤ 15 then 15 - t else t - 15), bitsToNat (ms.get! t) 0 65536 40)

def mkNets (T : Tables) : List (List (Nat × Nat)) :=
  [routeNet (T.gearT.get! 0), routeNet (T.gearT.get! 1), cycleNet (T.gearT.get! 2) 24, cycleNet (T.gearT.get! 3) 1]

/-- The place where bit `j` of the result comes from. -/
def swapFrom (st : Nat × Nat) (j : Nat) : Nat :=
  if st.2.testBit j then j + st.1 else if st.1 ≤ j && st.2.testBit (j - st.1) then j - st.1 else j
def networkFrom (l : List (Nat × Nat)) (j : Nat) : Nat := l.foldr swapFrom j

end GearCube
