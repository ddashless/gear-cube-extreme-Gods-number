import GearCube.Cover
open GearCube
def k : Kind → String | .corner => "c" | .gear => "g" | .centre => "x" | .edge => "e"
def s (p : Pt) : String := s!"{k p.kind} {p.x} {p.y} {p.z} {p.t}"
#eval IO.println (String.join (pieces.map fun p => s!"{s p} | {s (small .F p)} | {s (small .R p)} | {s (small .U p)} | {s (small .D p)} | {s (go hard p)}\n"))
