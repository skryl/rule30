import Rule30.DoubleTapeProbeDriveStart

/-! Reversal by timing actual zero events. A moving frame carries
a finite row and its western edge. An advance is ordinary Rule 30
for a multiple of 256 ticks. A direction change touches at most
one site and leaves the edge unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
open Ruler
set_option Elab.async false

structure Memory where
  cells : Row
  edge : Int

def pin (z : Memory) := sign z.cells
def low (z : Memory) := read (frame z.cells 1) fast
def advance (z : Memory) (n : Nat) : Memory := ⟨frame z.cells (256*n),z.edge-512*n⟩
def setPin (z : Memory) (b : Bool) : Memory := ⟨request z.cells b,z.edge⟩
def init (b : Bool) : Memory := ⟨seed fast b,-6⟩

structure Valid (z : Memory) : Prop where
  edge : Center.Edge z.cells z.edge
  ready : ∃ d, Ready z.cells fast (pin z) d

variable {z : Memory} {b : Bool} {n : Nat}

theorem init.valid (b : Bool) : Valid (init b) := by
  have a := seed.ready fast b
  refine ⟨seed.edge fast b,0,?_⟩
  rw [show pin (init b)=b by rw [pin,sign,init];simp [a.pin]]
  exact a

theorem init.low (b : Bool) : low (init b)=0 := (seed.ready fast b).measure.1

theorem init.pin (b : Bool) : Mirror.pin (init b)=b := by
  rw [Mirror.pin,sign,init]
  simp [(seed.ready fast b).pin]

theorem advance.zero (z : Memory) : advance z 0=z := by
  simp [advance,Ruler.origin]

theorem advance.add (z : Memory) (a c : Nat) :
    advance z (a+c)=advance (advance z a) c := by
  simp only [advance,Nat.mul_add,Ruler.add]
  congr 1
  omega

theorem Valid.left (a : Valid z) : z.edge≤ -2 := by
  obtain ⟨d,w⟩ := a.ready
  have on : z.cells (-2)=true := (w 4).trans
    ((show ∀ b d, (input fast b d).testBit 4=true by decide +kernel) _ _)
  exact Int.le_of_not_gt (fun h => Bool.false_ne_true ((a.edge.2 _ h).symm.trans on))

theorem setPin.pin (z : Memory) (b : Bool) : Mirror.pin (setPin z b)=b := by
  simp [Mirror.pin,setPin,sign,request]

theorem setPin.single (a : Valid z) (b : Bool) (j : Int) :
    (setPin z b).cells j≠z.cells j ↔ Mirror.pin z≠b ∧ j= -1 := by
  obtain ⟨d,w⟩ := a.ready
  by_cases e : Mirror.pin z=b
  · subst b
    simp [setPin,w.keep]
  rw [show b= !Mirror.pin z from (show ∀ u v : Bool, u≠v → v= !u by decide) _ _ e]
  exact (w.single j).trans (by simp)

theorem Valid.set (a : Valid z) (b : Bool) : Valid (setPin z b) := by
  have keep (j : Int) (le : j≤z.edge) : (setPin z b).cells j=z.cells j :=
    if_neg (by have := a.left;omega)
  obtain ⟨d,w⟩ := a.ready
  refine ⟨⟨(keep _ (Int.le_refl _)).trans a.edge.1,
    fun j l => (keep j (Int.le_of_lt l)).trans (a.edge.2 _ l)⟩,d,?_⟩
  rw [setPin.pin]
  exact w.select b

theorem Valid.same (a : Valid z) (n : Nat) : Mirror.pin (advance z n)=Mirror.pin z := by
  obtain ⟨d,w⟩ := a.ready
  have h := (w.successive (by decide) n).pin
  change (advance z n).cells (-1)= !Mirror.pin z at h
  rw [Mirror.pin,sign,h,Bool.not_not]

theorem Valid.measure (a : Valid z) (n : Nat) :
    Mirror.low (advance z n)=(Mirror.low z+n*(if Mirror.pin z then 1 else 7))%8 := by
  obtain ⟨d,w⟩ := a.ready
  have e : Mirror.low z=d.val := w.measure.1
  rw [e]
  exact (w.successive (by decide) n).measure.1

theorem Valid.after (a : Valid z) (n : Nat) : Valid (Mirror.advance z n) := by
  obtain ⟨d,w⟩ := a.ready
  have g := a.edge.after (256*n)
  refine ⟨⟨?_,?_⟩,Octet.after (Mirror.pin z) d n,?_⟩
  · change run z.cells (256*n) (z.edge-512*↑n+↑(256*n:Nat))=true
    rw [show z.edge-512*↑n+↑(256*n:Nat)=z.edge-↑(256*n:Nat) by omega,g.1]
  · intro j lo
    exact g.2 _ (by dsimp [Mirror.advance] at lo;omega)
  rw [a.same]
  exact w.successive (by decide) n

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
