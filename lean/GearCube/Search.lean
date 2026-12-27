import GearCube.Tables
import GearCube.Twist
/-! # The search programs

A level is a set of untwisted positions: 24 blocks of 20160 rows, and each row is a number with 40320 bits. -/
namespace GearCube
set_option compiler.extract_closed false

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

abbrev Level := Array (Array Nat)
def rowOf (A : Level) (r : Nat) : Nat := (A.getD (r / 20160) #[]).getD (r % 20160) 0

/-- An untwisted position: its row and its bit. -/
structure St where
  r : Nat
  i : Nat
deriving DecidableEq

structure Setup where
  T : Tables
  nets : List (List (Nat × Nat))
  /-- The solved position. -/
  start : St
def mkSetup (u : Unit) : Setup := let T := mkTables u; { T, nets := mkNets T, start := ⟨0, place (List.range 8) T.gear.toList⟩ }

def Setup.back (S : Setup) (f : Face) (r : Nat) : Nat := (S.T.rowB.getD f.num #[]).getD r 0
def Setup.net (S : Setup) (f : Face) (x : Nat) : Nat := network (S.nets.getD f.num []) x

/-- Everything in `A`, or one turn of `f` away from it, in row `r`. -/
def faceRow (S : Setup) (A : Level) (f : Face) (r : Nat) : Nat :=
  let r1 := S.back f r
  let r2 := S.back f r1
  let r3 := S.back f r2
  let x := rowOf A r3
  let x := S.net f x ||| rowOf A r2
  let x := S.net f x ||| rowOf A r1
  S.net f x ||| rowOf A r
def newRow (S : Setup) (A : Level) (r : Nat) : Nat :=
  faceRow S A .F r ||| faceRow S A .R r ||| faceRow S A .U r ||| faceRow S A .D r

/-- Build a level row by row, on all processors. -/
def build (row : Nat → Nat) : Level :=
  let ts := (List.range 24).map fun z => Task.spawn fun _ => Array.ofFn (n := 20160) fun k => row (20160 * z + k.val)
  ⟨ts.map Task.get⟩
def spread (S : Setup) (A : Level) : Level := build (newRow S A)

/-! ## Following a sequence of moves -/

def step (S : Setup) (f : Face) (s : St) : St :=
  ⟨(S.T.rowT.getD f.num #[]).getD s.r 0, (S.T.gearT.getD f.num #[]).getD s.i 0⟩
def steps (S : Setup) (f : Face) : Nat → St → St
  | 0, s => s
  | n + 1, s => step S f (steps S f n s)
def turn (S : Setup) (m : Move) (s : St) : St := steps S m.face (m.amount % 4) s
def run (S : Setup) : St → List Move → St
  | s, [] => s
  | s, m :: w => run S (turn S m s) w
/-! ## Do the twists of a sequence reach everything? -/

/-- Over the numbers modulo 3: do these vectors with `d` entries generate all vectors? -/
def generates : Nat → List (List Nat) → Bool
  | 0, _ => true
  | d + 1, vs => match vs.find? fun v => v.headD 0 % 3 != 0 with
    | none => false
    | some u =>
      let u0 := u.headD 0
      let ut := u.drop 1
      generates d (vs.map fun v =>
        let c := 2 * v.headD 0 * u0 % 3
        if c = 0 then v.drop 1 else List.zipWith (fun a b => (a + c * b) % 3) (v.drop 1) ut)

/-- Which places of gears a side turn twists. -/
def slot (f : Face) : List Nat := ((cores.drop 8).take 8).map fun p => match f with
  | .F => if p.z = 1 then 1 else 0
  | .R => if p.x = 1 then 1 else 0
  | _ => 0
def slotTab : Array (List Nat) := #[slot .F, slot .R]
/-- The vectors of the side turns of a sequence that starts at `s`. -/
def vectors (S : Setup) : St → List Move → List (List Nat)
  | _, [] => []
  | s, m :: w =>
    let l := vectors S (turn S m s) w
    if side m.face then (through (slot m.face) (S.T.gear.getD s.i [])) :: l else l

def St.num (s : St) : Nat := s.r * 40320 + s.i
/-- If the twists of `w` reach everything: the position that `w` solves, and the position that `w` makes. -/
def leaf (S : Setup) (w : List Move) : List St :=
  if w.all (fun m => decide (1 ≤ m.amount ∧ m.amount < 4)) && generates 8 (vectors S S.start w) then [run S S.start (neg w), run S S.start w] else []

/-! ## Finding sequences.  Nothing here is trusted: `leaf` tests every sequence again. -/

/-- A vector modulo 3 as two masks of 8 bits, and a basis of such vectors. -/
@[inline] def addV (x y : UInt32) : UInt32 :=
  let xa := x &&& 255; let xb := x >>> 8; let ya := y &&& 255; let yb := y >>> 8
  let o := (xa &&& (255 ^^^ (ya ||| yb))) ||| (ya &&& (255 ^^^ (xa ||| xb))) ||| (xb &&& yb)
  let t := (xb &&& (255 ^^^ (ya ||| yb))) ||| (yb &&& (255 ^^^ (xa ||| xb))) ||| (xa &&& ya)
  o ||| (t <<< 8)
@[inline] def negV (x : UInt32) : UInt32 := (x >>> 8) ||| ((x &&& 255) <<< 8)
/-- Basis entries: pivot bit and vector whose pivot entry is 1. -/
def reduceV : List (UInt32 × UInt32) → UInt32 → UInt32
  | [], v => v
  | (p, b) :: l, v => reduceV l (if v &&& p != 0 then addV v (negV b) else if (v >>> 8) &&& p != 0 then addV v b else v)
/-- The larger basis, or nothing if the vector adds nothing.  New entries go to the end. -/
def insertV (l : List (UInt32 × UInt32)) (v : UInt32) : Option (List (UInt32 × UInt32)) :=
  let v := reduceV l v
  if v = 0 then none else
    let m := (v ||| (v >>> 8)) &&& 255
    let p := m &&& (0 - m)
    some (l ++ [(p, if v &&& p != 0 then v else negV v)])

structure Gen where
  S : Setup
  /-- Side turn vectors as masks, for each gear arrangement. -/
  maskF : Array UInt32
  maskR : Array UInt32
def mkGen (S : Setup) : Gen :=
  let mk (f : Face) := S.T.gear.map fun l => ((through (slot f) l).foldr (fun b (a : Nat) => 2 * a + b) 0).toUInt32
  { S, maskF := mk .F, maskR := mk .R }

def rnd (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)

def okNext (last : Option Face) (f : Face) : Bool := match last with
  | none => true
  | some g => !(f == g) && !(f == .U && g == .D)

/-- All sequences of `n` more moves in which the basis reaches 8 vectors with the last move. -/
def extend (G : Gen) : (n : Nat) → Option Face → Nat → Nat → List (UInt32 × UInt32) → List Move → Array (List Move) → Array (List Move)
  | 0, _, _, _, _, _, out => out
  | n + 1, last, i, rank, basis, path, out => Id.run do
    let mut out := out
    for f in faces do
      if okNext last f then
        let nb := match f with
          | .F => insertV basis (G.maskF.get! i)
          | .R => insertV basis (G.maskR.get! i)
          | _ => none
        let (rank', basis') := match nb with
          | some b => (rank + 1, b)
          | none => (rank, basis)
        if rank' + n ≥ 8 then
          let mut j := i
          for a in [1, 2, 3] do
            j := (G.S.T.gearT.getD f.num #[]).getD j 0
            if rank' = 8 then out := out.push (⟨f, a⟩ :: path) else if n > 0 then
              out := extend G n (some f) j rank' basis' (⟨f, a⟩ :: path) out
    return out

/-- A random start of `k` moves, extended to `len` moves in all ways. -/
def fromSeed (G : Gen) (len k : Nat) (seed : UInt64) (out : Array (List Move)) : Array (List Move) := Id.run do
  let mut x := seed
  let mut last : Option Face := none
  let mut i := G.S.start.i
  let mut rank := 0
  let mut basis := []
  let mut path := []
  for _ in [0:k] do
    let mut f := Face.F
    for _ in [0:50] do
      x := rnd x
      f := match (x >>> 20) &&& 3 with | 0 => .F | 1 => .R | 2 => .U | _ => .D
      if okNext last f then break
    let a := ((x >>> 30) % 3).toNat + 1
    match (match f with | .F => insertV basis (G.maskF.get! i) | .R => insertV basis (G.maskR.get! i) | _ => none) with
    | some b => basis := b; rank := rank + 1
    | none => pure ()
    for _ in [0:a] do i := (G.S.T.gearT.getD f.num #[]).getD i 0
    path := ⟨f, a⟩ :: path
    last := some f
  if rank + (len - k) < 8 || rank ≥ 8 then return out
  return extend G (len - k) last i rank basis path out

/-- Test a sequence (given backwards) and keep the numbers of its positions. -/
def keep (S : Setup) (len : Nat) (marks : Array Nat) (p : List Move) : Array Nat :=
  if p.length ≤ len then (leaf S p.reverse).foldl (fun m s => m.push s.num) marks else marks
/-- The positions found from `count` random starts. -/
def chunkFrom (G : Gen) (S : Setup) (len k : Nat) : (count : Nat) → UInt64 → Array Nat → Array Nat
  | 0, _, marks => marks
  | c + 1, x, marks =>
    let x := rnd (rnd x)
    chunkFrom G S len k c x ((fromSeed G len k x #[]).foldl (keep S len) marks)
def chunk (G : Gen) (S : Setup) (len k count seed : Nat) : Array Nat :=
  chunkFrom G S len k count (rnd (seed * 1000003 + 12345).toUInt64) #[]

/-! ## At most 18 -/

def mark (B : ByteArray) (n : Nat) : ByteArray :=
  B.set! (n / 8) ((B.get! (n / 8)).toNat ||| 1 <<< (n % 8)).toUInt8
def markAll (B : ByteArray) (l : Array Nat) : ByteArray := l.foldl mark B

def zeros : Nat → ByteArray → ByteArray
  | 0, B => B
  | n + 1, B => zeros n (B.push 0)

/-- Batches of 16 chunks, each on its own processor. -/
def seeds (G : Gen) (S : Setup) (len k count : Nat) : Nat → ByteArray → ByteArray
  | 0, B => B
  | b + 1, B =>
    let ts := (List.range 16).map fun t => Task.spawn fun _ => chunk G S len k count (16 * b + t)
    seeds G S len k count b (ts.foldl (fun B t => markAll B t.get) B)

/-- The `n` bytes from `lo` on as one number. -/
def bytesToNat (B : ByteArray) : (fuel lo n : Nat) → Nat
  | 0, lo, _ => (B.get! lo).toNat
  | fuel + 1, lo, n => if n ≤ 1 then (B.get! lo).toNat else
    bytesToNat B fuel lo (n / 2) ||| (bytesToNat B fuel (lo + n / 2) (n - n / 2)) <<< (8 * (n / 2))
def toLevel (B : ByteArray) : Level := build fun r => bytesToNat B 13 (5040 * r) 5040

/-- Add the positions of some more sequences of at most `n` moves to a level. -/
def addWords (S : Setup) (n : Nat) (A : Level) (ws : List (List Move)) : Level :=
  let ss := (ws.filter fun w => decide (w.length ≤ n)).bind (leaf S)
  build fun r => ss.foldl (fun x s => if s.r = r then x ||| 1 <<< s.i else x) (rowOf A r)

def isFull (A : Level) : Bool :=
  let ts := (List.range 24).map fun z => Task.spawn fun _ => allBelow 20160 fun k => rowOf A (20160 * z + k) == 2 ^ 40320 - 1
  ts.all Task.get

/-- The whole search for "at most 18".  Seeds of 14 moves, spread four times, and a few more sequences. -/
def upperSearch (S : Setup) (G : Gen) (k count batches bytes : Nat) (more : List (List Move)) : Bool :=
  let A := toLevel (seeds G S 14 k count batches (zeros bytes ByteArray.empty))
  let A := spread S A
  let A := spread S A
  let A := spread S A
  isFull (addWords S 18 (spread S A) more)

/-! ## At least 18 -/

def single (s : St) : Level := build fun r => if r = s.r then 1 <<< s.i else 0
def inLevel (A : Level) (s : St) : Bool := (rowOf A s.r).testBit s.i

def inside : Option Level → St → Bool
  | none, _ => true
  | some A, s => inLevel A s

def dot : List Nat → List Nat → Nat
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0
/-- All lists of `n` numbers below 3. -/
def ternary : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (ternary n).bind fun l => [0 :: l, 1 :: l, 2 :: l]

/-- Codes 8 to 15 are the gears. -/
def gearPt (j : Nat) : Pt := cores.getD (8 + j) ⟨.corner, 0, 0, 0, 0⟩
/-- No choice of turn amounts, with these faces and these amounts modulo 4, also solves the twists of the
position made by `g`: some weights `f` vanish on the vectors of all side turns, but not on the twist that is left. -/
def twistLeft (S : Setup) (weights : List (List Nat)) (g : List Move) (s : St) (w : List Move) : Bool :=
  let vs := vectors S s w
  let t := (List.range 8).map fun j => (go w (go g (gearPt j))).t
  weights.any fun f => vs.all (fun v => dot f v % 3 == 0) && dot f t % 3 != 0

/-- Every turn, with its amount modulo 4. -/
def turns4 : List Move :=
  [⟨.F, 0⟩, ⟨.F, 1⟩, ⟨.F, 2⟩, ⟨.F, 3⟩, ⟨.R, 0⟩, ⟨.R, 1⟩, ⟨.R, 2⟩, ⟨.R, 3⟩, ⟨.U, 1⟩, ⟨.U, 2⟩, ⟨.U, 3⟩, ⟨.D, 1⟩, ⟨.D, 2⟩, ⟨.D, 3⟩]

/-- Follow all sequences that stay inside the given sets.  Whenever the untwisted puzzle is solved, `twistLeft` has to hold. -/
def follow (S : Setup) (left : List Move → Bool) : List (Option Level) → St → List Move → Bool
  | [], s, path => s != S.start || left path.reverse
  | A :: sets, s, path => (s != S.start || left path.reverse) && turns4.all fun m =>
    let t := turn S m s
    if inside A t then follow S left sets t (m :: path) else true

/-- The whole search for "at least 18": no sequence of 17 moves solves the position made by `g`. -/
def lowerSearch (S : Setup) (g : List Move) : Bool :=
  let h := run S S.start g
  let sp := spread S
  -- positions within 8 moves of `h`
  let a := sp (sp (sp (sp (sp (sp (sp (sp (single h))))))))
  -- positions within 0 to 8 moves of the solved one
  let b0 := single S.start
  let b1 := sp b0
  let b2 := sp b1
  let b3 := sp b2
  let b4 := sp b3
  let b5 := sp b4
  let b6 := sp b5
  let b7 := sp b6
  let b8 := sp b7
  -- the possible positions after 8 moves, then after 7, 6 and 5
  let n8 := build fun r => rowOf a r &&& newRow S b8 r
  let n7 := sp n8
  let n6 := sp n7
  let n5 := sp n6
  let weights := ternary 8
  follow S (twistLeft S weights g h) [none, none, none, none, some n5, some n6, some n7, some n8,
    some b8, some b7, some b6, some b5, some b4, some b3, some b2, some b1, some b0] h []

/-- Letters `a` to `l` for `F F2 F3 R R2 R3 U U2 U3 D D2 D3`; sequences end with a space. -/
def readWords (s : String) : List (List Move) :=
  (s.split (· = ' ')).map fun w => w.toList.map fun c =>
    let n := c.toNat - 97
    ⟨faces.getD (n / 3) .F, n % 3 + 1⟩

/-- The tables, built once when the program starts. -/
def setup : Setup := mkSetup ()
def gen : Gen := mkGen setup

end GearCube
