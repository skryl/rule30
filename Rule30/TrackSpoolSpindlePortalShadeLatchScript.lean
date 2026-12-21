import Rule30.TrackSpoolSpindlePortalShadeLatchAction

/-!
Every prefix of a fixed sequence of commands carries both live
bits. The continuations are specified before any data is supplied.
The preceding sum takes one independent record per input bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}
variable {g u : List Op} {swap : Bool} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

def program : List Op → Tape → Tape
  | [],s => s
  | c::g,s => c.load (program g s)
def ticks : List Op → Nat
  | [] => 0
  | c::g => c.ticks+ticks g
def width : List Op → Nat
  | [] => 0
  | c::g => c.width+width g
def eval : List Op → State → State
  | [],q => q
  | c::g,q => eval g (c.apply q)

theorem sizeBound (g : List Op) : width g≤34*g.length ∧ ticks g≤24*g.length := by
  induction g with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons c g ih =>
    have p : c.width≤34 ∧ c.ticks≤24 := by cases c <;> decide
    rw [width,ticks,List.length_cons];omega

theorem splitCode (g u : List Op) (s : Tape) :
    program (g++u) s=program g (program u s) ∧
    width (g++u)=width g+width u ∧ ticks (g++u)=ticks g+ticks u := by
  induction g with
  | nil => simp [width,ticks,program]
  | cons c g ih =>
    simp only [List.cons_append,program,ticks,width,ih.1,ih.2.1,ih.2.2,Nat.add_assoc]
    exact ⟨trivial,trivial,trivial⟩

theorem execute (l : 2≤n) (h : drop x n=join q (program g s)) :
    drop (steps x (ticks g)) (n+width g)=join (eval g q) s := by
  induction g generalizing x n q with
  | nil => exact h
  | cons c g ih =>
    rw [program] at h
    rw [ticks,width,steps_add,←Nat.add_assoc,eval]
    exact ih (by omega) (Op.go l h)

def source (z : List Bool) (swap : Bool) (g : List Op) : Tape :=
  Rec.concat (fun _=>false) 3
    (Renew.adapter .keep
      (Restart.load (Binary.Field.script z) (install swap (program g (fun _=>false)))))

def age (m : Nat) := 4+495*m
def base (m : Nat) := 22+713*m
def inputState (z : List Bool) := classify (Binary.Field.tally z false)
def date (m : Nat) (g : List Op) := age m+157+ticks g
def site (m : Nat) (g : List Op) := base m+197+width g
def reached (z : List Bool) (swap : Bool) (g : List Op) :=
  eval g ((inputState z).layout swap)

theorem initial (z : List Bool) (swap : Bool) (g : List Op) :
    Restart.At (steps (source z swap g) (age z.length)) (base z.length)
      (Binary.Field.tally z false,false) (install swap (program g (fun _=>false))) := by
  have p : drop (source z swap g) (2+1)=Renew.adapter .keep
      (Restart.load (Binary.Field.script z) (install swap (program g (fun _=>false)))) :=
    Rec.tail ..
  obtain ⟨h,w⟩ := Renew.release (by decide) p
  rw [age,steps_add]
  have u := Junction.Pad.charge (w:=z) (i:=0) (n:=22) ⟨by decide,h,w⟩
  rwa [Junction.Pad.total,Nat.zero_add] at u

theorem loaded (z : List Bool) (swap : Bool) (g : List Op) :
    let x := source z swap g
    let n := base z.length
    let t := age z.length
    steps x (t+141) (n+177)=(!(inputState z).lo) ∧
    steps x (t+141) (n+178)=(inputState z).hi ∧
    drop (steps x (t+157)) (n+197)=join ((inputState z).layout swap) (program g (fun _=>false)) := by
  obtain ⟨l,h,p⟩ := initial z swap g
  dsimp only
  rw [steps_add,steps_add _ _ 157]
  exact launch l h p

theorem visit (z : List Bool) (swap : Bool) (g u : List Op) :
    drop (steps (source z swap (g++u)) (date z.length g)) (site z.length g)=
      join (reached z swap g) (program u (fun _=>false)) := by
  have p := (loaded z swap (g++u)).2.2
  rw [(splitCode g u _).1] at p
  rw [date,steps_add]
  exact execute (by omega) p

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
