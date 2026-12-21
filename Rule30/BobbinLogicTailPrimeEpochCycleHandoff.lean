import Rule30.BobbinLogicTailPrimeEpochCycleWait

/-!
The controller east of a changing high digit has a primitive
hold or flip schedule. Any initial payload is allowed, including
three independently writable cells. A change of the high digit is
used to write an operand on the next command, at every visit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y : Row} {m k i j t : Nat}

theorem changing (h : Drive x m 1 (k+1)) : Anti (a x m) (k+1) := by
  simpa only [a,Nat.one_mul] using h.anti

theorem primitive (h : Drive x m 1 (k+1)) (e : i<2^(k+1)) (f : j<2^(k+1))
    (d : ∀t<2^(k+1), choose x m (i+t)=choose x m (j+t)) : i=j :=
  (changing h).requests e f d

theorem legal (x : Row) (m i : Nat) (l : b x m i=true) : choose x m i=true := by
  rw [control,l,Bool.true_or]

def command (x : Row) (m i : Nat) := op (choose x m i) (b x m i)

theorem opposite (h : choose x m i≠choose x m j) (w : Bool × Bool × Bool) :
    (command x m i (command x m j w)).2.1=(!(command x m j (command x m i w)).2.1) := by
  have n : choose x m j=(!choose x m i) :=
    (show ∀u v : Bool,u≠v → v=(!u) by decide) _ _ h
  rw [command,command,n]
  apply reverse _ _ _ (legal x m i)
  intro l
  have a := legal x m j l
  rw [n] at a
  exact (show ∀u : Bool, (!u)=true → u=false by decide) _ a

theorem switches (h : Drive x m 1 (k+1)) :
    ∃i<2^k, ∀ w : Bool × Bool × Bool,
      (command x m i (command x m (i+2^k) w)).2.1 =
        (!(command x m (i+2^k) (command x m i w)).2.1) := by
  obtain ⟨i,l,e⟩ := (changing h).switch
  exact ⟨i,l,opposite e⟩

def seed (x : Row) (m i : Nat) (s : Tape) := load (frame x i) m s

def register (x : Row) (m k i : Nat) (s : Tape) (j : Nat) :=
  data (seed x m i s) m (pace k*j)

theorem start (x : Row) (m k i : Nat) (s : Tape) :
    register x m k i s 0=(s 0,s 1,s 2) := initial _ _ _

theorem Returns.align (h : Returns x m (2^(k+1))) (i : Nat) (s : Tape) (j : Nat) :
    register x m k i s j=data (seed x m i s) m j :=
  ((h.phase i).replace (before _ _ _)).read j

/-- No resetting or injecting data at later boundaries. -/
theorem Returns.run (h : Returns x m (2^(k+1))) (i : Nat) (s : Tape) (j : Nat) :
    register x m k i s (j+1)=command x m (i+j) (register x m k i s j) := by
  have q := (before (frame x i) m s).control j
  rw [h.align,h.align,step,command,seed,q.1,q.2]
  simp only [control,b,←Ruler.add]

theorem Returns.handoff (h : Returns x m (2^(k+1))) (i : Nat) (s : Tape) (j : Nat) :
    let d := register x m k i s
    (d (j+2)).2.2=((d j).2.2 ^^ (((d j).1==(d j).2.1) && ((d j).1 ^^ (d (j+1)).1))) := by
  dsimp only
  rw [h.align,h.align,h.align]
  exact nextWrite _ _ _

/-- Initialize X to select rising or falling transitions, while Y
can initially take either value and all further cells are free. -/
theorem Returns.write (h : Returns x m (2^(k+1))) (i : Nat) (s : Tape) :
    (register x m k i s 2).2.2=(s 2 ^^ ((s 0==s 1) && choose x m i)) := by
  have u := h.handoff i s 0
  dsimp only at u
  rw [h.run i s 0,start,Nat.add_zero] at u
  simpa only [command,op,(show ∀a b : Bool,(a ^^ (a ^^ b))=b by decide)] using u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
