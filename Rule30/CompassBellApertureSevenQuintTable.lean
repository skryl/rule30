import Rule30.CompassBellApertureSevenMirrorControl

/-!
Five possible read states. Four are ordinary input pairs. A fifth
indicates that the front has been delayed. Each state independently
selects a stationary report or permanent silence.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quint

abbrev State := Fin 5
abbrev Gate := Fin 32

def program (g : Gate) : Nat :=
  [0xefe5ff175f0, 0xf77cbf975f0, 0xbefbff175f0, 0xebbbff775f0,
   0xfbf5ff175f0, 0x5cbcbf975f0, 0xdf7dff175f0, 0x7774bfd75f0,
   0xfb5fff175f0, 0xcbfa5f975f0, 0xbef5ff175f0, 0x8fbfff775f0,
   0x5ebfff175f0, 0xf77ddf775f0, 0xf7fbff175f0, 0xdfdebf975f0,
   0xcbbbff775f0, 0xeef5ff175f0, 0x777ddf775f0, 0xaf5fff175f0,
   0x0fbfff775f0, 0x2ff5ff175f0, 0xf7fa5f975f0, 0xebffdfd75f0,
   0xf774bfd75f0, 0xd77dff175f0, 0xdcbcbf975f0, 0x777cefd75f0,
   0x6bbbff775f0, 0xfdfdff175f0, 0x777cbf975f0, 0xdfe5ff175f0][g.val]!

def word (s : State) : Nat := [0x1b7b0205f40,0x66950,0x3dd97b40,0x2d45bf40,0xfa05f40][s.val]!
def span (s : State) : Nat := [41,19,30,35,28][s.val]!

def pair (a b : Bool) : State :=
  ⟨a.toNat+2*b.toNat,by cases a <;> cases b <;> decide⟩

def label (a b z : Bool) : State := if z then 4 else pair a b

def eval (g : Gate) (s : State) := g.val.testBit s.val

def encode (a b c d e : Bool) : Gate :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat,
    by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide⟩

theorem allMaps (p : Bool → Bool → Bool) (q : Bool) :
    ∃ g : Gate, eval g 4=q ∧ ∀ a b,eval g (pair a b)=p a b := by
  have t : ∀ a b c d e : Bool, let g:=encode a b c d e; eval g 0=a ∧ eval g 1=b ∧
      eval g 2=c ∧ eval g 3=d ∧ eval g 4=e := by decide +kernel
  obtain ⟨p0,p1,p2,p3,p4⟩ := t (p false false) (p true false) (p false true) (p true true) q
  refine ⟨_,p4,?_⟩
  intro u v
  cases u <;> cases v
  · exact p0
  · exact p2
  · exact p1
  · exact p3

set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

theorem checked (g : Gate) (s : State) :
    Motion.check 1 1 (· == (eval g s).toNat) (Motion.pulses 44 (program g))
      ⟨span s,[word s]⟩=true := by decide +revert +kernel

end Rule30.Watched.Control.Seven.Edge.Quint
