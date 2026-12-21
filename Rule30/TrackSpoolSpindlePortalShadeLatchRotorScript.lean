import Rule30.TrackSpoolSpindlePortalShadeLatchRotorIn

/-!
The saturated sum and a fresh Boolean choose one of eight raw
states. Every prefix has the same phase across all inputs. Each
two-tick increment and each 41-tick permutation leaves the same
nine-ray format and prepares the next command on this very orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
namespace Rotor
variable {q : Index} {g u : List Op} {z : List Bool}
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
def eval : List Op → Index → Index
  | [],q => q
  | c::g,q => eval g (c.apply q)

theorem sizeBound (g : List Op) : width g≤60*g.length ∧ ticks g≤41*g.length := by
  induction g with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons c g ih =>
    have p : c.width≤60 ∧ c.ticks≤41 := by cases c <;> decide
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

def install (b : Bool) (s : Tape) :=
  load false (sumLoad (front b (adapt b s)))

def start (n : Nat) (b : Bool) := n+179+(widthIn b-5)

theorem launchPair (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install b s) :
    drop (steps x 156) (start n b)=Latch.join (classify i) (adapt b s) := by
  have w := (Stage.unpack d).1
  have p := (split (issue l w h)).2
  have v := (forward l h d).2
  obtain ⟨_,_,u,f⟩ := contact (by omega) (input p) v
  rw [show 156=60+(81+15) by decide,steps_add,steps_add _ 81 15]
  exact armed (by omega) u f

theorem launch (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=install b s) :
    drop (steps x 199) (n+259)=join (encode (classify i) b) s := by
  have p := launchPair l h d
  rw [show 199=156+43 by decide,steps_add,
    show n+259=start n b+(widthOut b-4) by cases b <;> rfl]
  exact enter (by unfold start;omega) p

def source (z : List Bool) (b : Bool) (g : List Op) : Tape :=
  Rec.concat (fun _=>false) 3
    (Renew.adapter .keep
      (Restart.load (Binary.Field.script z) (install b (program g (fun _=>false)))))

def age (m : Nat) := 4+495*m
def base (m : Nat) := 22+713*m
def state (z : List Bool) := classify (Binary.Field.tally z false)
def date (m : Nat) (g : List Op) := age m+199+ticks g
def site (m : Nat) (g : List Op) := base m+259+width g
def reached (z : List Bool) (b : Bool) (g : List Op) :=
  eval g (encode (state z) b)

theorem initial (z : List Bool) (b : Bool) (g : List Op) :
    Restart.At (steps (source z b g) (age z.length)) (base z.length)
      (Binary.Field.tally z false,false) (install b (program g (fun _=>false))) := by
  have p : drop (source z b g) (2+1)=Renew.adapter .keep
      (Restart.load (Binary.Field.script z) (install b (program g (fun _=>false)))) :=
    Rec.tail ..
  obtain ⟨h,w⟩ := Renew.release (by decide) p
  rw [age,steps_add]
  have u := Junction.Pad.charge (w:=z) (i:=0) (n:=22) ⟨by decide,h,w⟩
  rwa [Junction.Pad.total,Nat.zero_add] at u

theorem visit (z : List Bool) (b : Bool) (g u : List Op) :
    drop (steps (source z b (g++u)) (date z.length g)) (site z.length g)=
      join (reached z b g) (program u (fun _=>false)) := by
  obtain ⟨l,h,v⟩ := initial z b (g++u)
  have p := launch l h v
  rw [(splitCode g u _).1] at p
  rw [date,steps_add,steps_add _ _ 199]
  exact execute (by omega) p

end Rotor
end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
