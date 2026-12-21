import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDrive

/-!
After reading the decision, a separate counterfactual trial changes
it at exactly one site. The same periodic exterior remains. At every
later counter visit the increment follows the replacement bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Decision.Drive
open Grid.Revisit.ClockRail.Machine

def moment (m : Nat) (g : List Control.Act) := date m []+Control.ticks (pad g)+112
def wire (m : Nat) (g : List Control.Act) := site m []+Control.width (pad g)+167
def location (m : Nat) (g : List Control.Act) := (↑(moment m g):Int)-↑(wire m g)

theorem pin (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    steps (tape z b g f) (moment z.length g) (wire z.length g)=answer z b g f ∧
    drop (steps (tape z b g f) (moment z.length g)) (wire z.length g+1)=
      Renew.adapter .keep Race.tail := by
  rw [moment,steps_add]
  exact readout f (by unfold site base;omega) (entry z b g f)

theorem raw (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    Rule30.run (RingScan.row (tape z b g f)) (moment z.length g)
      (location z.length g)=answer z b g f := by
  have p := (pin z b g f).1
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add] at p
  exact p

def trial (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (v : Bool) :=
  Rec.trial (RingScan.row (tape z b g f)) (moment z.length g) (location z.length g) v

theorem support (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (j : Int) :
    trial z b g f (!answer z b g f) j≠
      Rule30.run (RingScan.row (tape z b g f)) (moment z.length g) j ↔
      j=location z.length g := by
  by_cases h : j=location z.length g
  · subst j
    simp [trial,Rec.trial,raw]
  simp [trial,Rec.trial,h]

theorem edited (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (v : Bool) :
    Restart.At (steps (Rec.edited (tape z b g f) (wire z.length g)
      (moment z.length g) v) 4) (ray z.length g) (0,v) Race.tail := by
  let n := wire z.length g
  let y := Rec.edited (tape z b g f) n (moment z.length g) v
  have p : drop y (n+1)=Renew.adapter .keep Race.tail := by
    refine Eq.trans ?_ (pin z b g f).2
    funext j
    rw [drop,drop,show wire z.length g=n by rfl]
    change replace (atTime (tape z b g f) (moment z.length g)) n v (n+1+j)=_
    rw [replace,if_neg (by omega),run_eq]
  have d : y n=v := by simp [y,Rec.edited,replace]
  obtain ⟨w,r⟩ := Renew.release (by unfold n wire;omega) p
  rw [d] at w
  exact ⟨by unfold ray;omega,w,r⟩

theorem changed (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query)
    (v : Bool) (k r : Nat) (h : r≤v.toNat*k) :
    let t := time z.length g+495*k+15*r
    let n := ray z.length g+713*k-1
    Rule30.run (trial z b g f v) (t-moment z.length g) (↑t-↑n)=(r != v.toNat*k) := by
  have e := endless (edited z b g f v) k
  rw [←steps_add,Nat.zero_add] at e
  have u := AndWave.exactFront e.2.1
  rw [show ray z.length g+713*k=ray z.length g+713*k-1+1 by unfold ray;omega] at u
  have q := forward_sample u h
  rw [run_eq,←steps_add,←run_eq] at q
  let t := time z.length g+495*k+15*r
  let n := ray z.length g+713*k-1
  have d := Rec.placed (tape z b g f) (wire z.length g) (moment z.length g) v t n
    (by unfold t time moment;omega)
  refine d.symm.trans ?_
  rw [show t-moment z.length g=4+495*k+15*r by unfold t time moment;omega]
  exact q

end Shade.Latch.Rotor.Decision.Drive
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
