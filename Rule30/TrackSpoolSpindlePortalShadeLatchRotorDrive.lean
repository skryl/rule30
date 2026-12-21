import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMachine
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorReturn

/-!
After a generated eight-state script, use the decision to select
the increment on every visit to a single periodic supply. Each
visit restores the suffix and a complete counter entry. The
homogeneous 713-ray stock has the same phase at time zero for
all inputs, predicates and scripts.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Decision.Drive
open Grid.Revisit.ClockRail.Machine
variable {x s : Tape} {n i t k r : Nat} {a b : Bool}

theorem fixed : Race.tail=Restart.room false Race.tail := by
  rw [Restart.room,Race.Guard.Stable.repeatable Grid.Revisit.ClockRail.Machine.stable]
  exact Race.Plain.next

theorem endless (h : Restart.At x n (i,b) Race.tail) (k : Nat) :
    Restart.At (steps x (495*k)) (n+713*k) (i+b.toNat*k,b) Race.tail := by
  induction k with
  | zero => simpa [steps]
  | succ k ih =>
    have d := ih.2.2.trans fixed
    have p := Restart.charge (i:=i+b.toNat*k) ih.1 ih.2.1 d
    rw [show (false != b)=b by cases b <;> rfl] at p
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc n,
      ←Nat.add_assoc i]
    exact ⟨by omega,p⟩

/-- Whole turns of the eight-state register adjust the epoch without
changing its value. Each turn adds 16 ticks, or one modulo 15. -/
def turns (g : List Control.Act) := (15-Control.ticks g%15)%15
def pad (g : List Control.Act) := g++List.replicate (8*turns g) .A

theorem lap (k : Nat) (q : Index) :
    Control.ticks (List.replicate (8*k) .A)=16*k ∧
    Control.width (List.replicate (8*k) .A)=24*k ∧
    Control.run (List.replicate (8*k) .A) q=q := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have h : ∀r : Index,Control.run (List.replicate 8 .A) r=r := by decide +kernel
    have e := Control.size_append (List.replicate (8*k) .A) (List.replicate 8 .A)
    rw [Nat.mul_succ,←List.replicate_append_replicate,e.1,e.2,ih.1,ih.2.1,Control.run_append,ih.2.2,h,
      Nat.mul_succ,Nat.mul_succ]
    exact ⟨rfl,rfl,rfl⟩

theorem same (g : List Control.Act) (q : Index) :
    Control.run (pad g) q=Control.run g q := by
  rw [pad,Control.run_append]
  exact (lap _ _).2.2

def time (m : Nat) (g : List Control.Act) := date m []+Control.ticks (pad g)+116
def ray (m : Nat) (g : List Control.Act) := site m []+Control.width (pad g)+187
def wall (m : Nat) (g : List Control.Act) := ray m g+713*((time m g+119)/120)
def tape (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :=
  seed z b (Control.load (pad g) (outlet f Race.tail))
def answer (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :=
  f (Control.run g (encode (state z) b))

theorem phase (m : Nat) (g : List Control.Act) :
    time m g%15=4 ∧ time m g≤543+495*m+Control.ticks g ∧
    ray m g≤804+713*m+Control.width g := by
  have e := Control.size_append g (List.replicate (8*turns g) .A)
  have p := lap (turns g) 0
  have d : Control.ticks (pad g)=Control.ticks g+16*turns g := by rw [pad,e.2,p.1]
  have r : Control.width (pad g)=Control.width g+24*turns g := by rw [pad,e.1,p.2.1]
  unfold time ray date site base age
  rw [d,r,ticks,width]
  unfold turns
  omega

theorem entry (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    drop (steps (tape z b g f) (date z.length []+Control.ticks (pad g)))
      (site z.length []+Control.width (pad g))=
      join (Control.run g (encode (state z) b)) (outlet f Race.tail) := by
  have e := Control.visit z b (pad g) [] (outlet f Race.tail)
  rw [List.append_nil,same,Control.load] at e
  exact e

theorem release (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    Restart.At (steps (tape z b g f) (time z.length g)) (ray z.length g)
      (0,answer z b g f) Race.tail := by
  rw [time,steps_add]
  exact mark (by unfold site;omega) (entry z b g f)

theorem exterior (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    drop (tape z b g f) (wall z.length g)=Race.Lock.phase 4 := by
  have e := Restart.Sync.recover (release z b g f).2.2
  rw [Race.Lock.phase,Race.Lock.bits,(phase z.length g).1] at e
  exact e

theorem running (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (k : Nat) :
    let u := answer z b g f
    Restart.At (steps (tape z b g f) (time z.length g+495*k))
      (ray z.length g+713*k) (u.toNat*k,u) Race.tail := by
  have h := endless (release z b g f) k
  rw [←steps_add,Nat.zero_add] at h
  exact h

theorem count (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (k r : Nat)
    (l : r≤(answer z b g f).toNat*k) :
    let t := time z.length g+495*k+15*r
    let d := ray z.length g+713*k-1
    Rule30.run (RingScan.row (tape z b g f)) t (↑t-↑d)=
      (r != (answer z b g f).toNat*k) := by
  have h := running z b g f k
  have e := AndWave.exactFront h.2.1
  rw [show ray z.length g+713*k=ray z.length g+713*k-1+1 by unfold ray;omega] at e
  have u := forward_sample e l
  rw [run_eq,←steps_add,←run_eq,atTime,Cascade.frame,Int.zero_add] at u
  exact u

theorem visible (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (k : Nat)
    (p : 0<k) :
    let t := time z.length g+495*k
    let d := ray z.length g+713*k-1
    Rule30.run (RingScan.row (tape z b g f)) t (↑t-↑d)=answer z b g f := by
  have e := count z b g f k 0 (Nat.zero_le _)
  have r (a : Bool) : (0 != a.toNat*k)=a := by
    cases a
    · simp
    simp [show 0≠k by omega]
  rw [r] at e
  exact e

theorem tables (z : List Bool) (b : Bool) (fs : List Control.Table) (f : Query)
    (k : Nat) :
    let g := Control.script fs
    let a := f (Control.point z b fs)
    Restart.At (steps (tape z b g f) (time z.length g+495*k))
      (ray z.length g+713*k) (a.toNat*k,a) Race.tail := by
  have h := running z b (Control.script fs) f k
  simp only [answer,Control.semantics] at h
  exact h

end Shade.Latch.Rotor.Decision.Drive
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
