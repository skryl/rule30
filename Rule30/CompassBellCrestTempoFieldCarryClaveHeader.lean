import Rule30.CompassBellCrestTempoFieldCarryClaveDecision

/-! Five raw bits identify each type of launch at every ordinary tick through the first report. The oscillator alarm itself needs only site two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def bits (x : Row) := (x 2,x 3,x 4,x 5,x 7)
def header (p : Nat) :=
  let z := Mast.fixed true p
  (z.testBit 2,z.testBit 3,z.testBit 4,z.testBit 5,z.testBit 7)
def shot (r : Nat → Row) (t : Nat) := bits (r t)=(true,true,true,true,true) ∨
  bits (r t)=(false,false,true,false,true) ∨ bits (r t)=(true,false,false,false,true)

def Read (r : Nat → Row) (t : Nat) (a b : Bool) :=
  shot r t ∧ (!r t 0)=a ∧ r (t+delay a) 1=b

variable {r : Nat → Row} {w : Word} {t k j i : Nat}

theorem table : ∀i : Fin 14,
    (header i.val=(true,true,true,true,true) ↔ i.val=4) ∧
    (header i.val=(false,false,true,false,true) ↔ i.val=9) ∧
    (header i.val=(true,false,false,false,true) ↔ i.val=0) := by decide +kernel

theorem Driven.code (g : Driven r w) (h : Earlier w j) (l : t<answer j) :
    bits (r t)=header (phase t) := by
  have p (i : Nat) (v : 2≤i) (u : i<8) : r t i=(Mast.fixed true (phase t)).testBit i :=
    ((g j h).1 t i (by omega) (by unfold answer at l;omega)).trans (raw t i u)
  change (r t ↑(2:Nat),r t ↑(3:Nat),r t ↑(4:Nat),r t ↑(5:Nat),r t ↑(7:Nat))=_
  rw [p 2 (by decide) (by decide),p 3 (by decide) (by decide),
    p 4 (by decide) (by decide),p 5 (by decide) (by decide),p 7 (by decide) (by decide)];rfl

theorem Driven.phase (g : Driven r w) (h : Earlier w j) (l : t<answer j) :
    shot r t ↔ t%14=0 ∨ t%14=5 ∨ t%14=10 := by
  obtain ⟨a,b,c⟩ := table ⟨Clave.phase t,by unfold Clave.phase;omega⟩
  dsimp only at a b c
  rw [shot,g.code h l,a,b,c]
  unfold Clave.phase
  omega

theorem Driven.launches (g : Driven r w) (l : ∀i,i≤t → ¬loss r i) :
    shot r t ↔ t%14=0 ∨ t%14=5 ∨ t%14=10 := by
  let j := (t+2)/14
  have a : Earlier w j := g.clean fun _ p => l _ (by unfold answer tick j at *;omega)
  exact g.phase a (by unfold answer tick j;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
