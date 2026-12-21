import Rule30.TrackSpoolSpindlePortalShadeLatchRotorBits
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorNeutral
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDrive

/-!
The compact positive loader feeds an arbitrary eight-state computation.
The resulting predicate enters the quartet on count zero. Repeated
swaps synchronize the next program without changing that count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
open RingScan Carry Shadow.Control Counter Growth
open Quartet (AtLabel)
open Quartet.Neutral (blocks strip)
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 6100

def header (x y z : Bool) (g : List Control.Act) (a : Query) :=
  Rec.concat (fun _=>false) 2 (Bits.install x y z
    (Control.load (pad g) (outlet a (Quartet.Port.enter.slot strip))))
def decision (x y z : Bool) (g : List Control.Act) (a : Query) :=
  a (Control.run g (Bits.binary x y z))
def moment (g : List Control.Act) := 8+Control.ticks (pad g)+116+48
def ray (g : List Control.Act) := 17+Control.width (pad g)+187+81
def tick (g : List Control.Act) := moment g+45*blocks (moment g)
def edge (g : List Control.Act) := Quartet.Neutral.cut (ray g) (moment g)
def ready (x y z : Bool) (g : List Control.Act) (a : Query) (s : Tape) :=
  tape (header x y z g a) (ray g) (moment g) s

variable (x y z : Bool) (g : List Control.Act) (a : Query) (s : Tape)

theorem epoch : tick g%15=7 := by
  have q := (phase 0 g).1
  rw [show time 0 g=203+Control.ticks (pad g)+116 by rfl] at q
  unfold tick moment
  omega

theorem fields (j : Nat) :
    header x y z g a j=
      if j=4 ∨ j=7 ∨ j=8 ∨ j=12 ∨ j=13 then x
      else if j=9 ∨ j=10 then y
      else if j=3 ∨ j=5 ∨ j=6 then z
      else header false false false g a j := by
  by_cases l : j<2
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),header,header,
      Rec.concat,Rec.concat,if_pos l,if_pos l]
  rw [header,header,Rec.concat,Rec.concat,if_neg l,if_neg l,Bits.projection]
  simp only [show (j-2=2 ∨ j-2=5 ∨ j-2=6 ∨ j-2=10 ∨ j-2=11) =
      (j=4 ∨ j=7 ∨ j=8 ∨ j=12 ∨ j=13) by apply propext;omega,
    show (j-2=7 ∨ j-2=8)=(j=9 ∨ j=10) by apply propext;omega,
    show (j-2=1 ∨ j-2=3 ∨ j-2=4)=(j=3 ∨ j=5 ∨ j=6) by apply propext;omega]

theorem execute :
    let q := Control.run g (Bits.binary x y z)
    drop (steps (header x y z g a) (8+Control.ticks (pad g)))
      (17+Control.width (pad g))=join q (outlet a (Quartet.Port.enter.slot strip)) := by
  have h : drop (header x y z g a) 2=Bits.install x y z
    (Control.load (pad g) (outlet a (Quartet.Port.enter.slot strip))) := Rec.tail ..
  have d := Control.execute (by omega) (Bits.launch (by decide) h)
  rw [same,←steps_add] at d
  exact d

theorem complete :
    AtLabel (steps (header x y z g a) (moment g)) (ray g) 0
      (Quartet.first (decision x y z g a)) ∧
    drop (steps (header x y z g a) (moment g)) (ray g)=strip := by
  have p := mark (by omega) (execute x y z g a)
  have r := Quartet.Port.start (i:=0) p.2.1 p.2.2
  rw [←steps_add,←steps_add] at r
  exact r

theorem enter :
    AtLabel (steps (ready x y z g a s) (tick g)) (edge g) 0
      (Quartet.first (decision x y z g a)) ∧
    drop (steps (ready x y z g a s) (tick g)) (edge g)=s := by
  obtain ⟨h,p⟩ := complete x y z g a
  exact connect h p s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
