import Rule30.CompassReceipt

/-!
After unbounded travel the old data bit comes back to the same
three cells. The final gate can copy, flip or replace it. The
whole controller is restored there with an arbitrary continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Trip
open Motion (Tape Left)
open Schedule (atTime)
open FiniteDriver (Machine)
open Wake.Write (Command)
open Ruler

def turn (n : Nat) := 195+15*n
def load (n : Nat) (o : Command) (w : Tape) := stem n (extend n (Relay.issue o (turn n) w))
def machine (n : Nat) (o : Command) :=
  (stemCode n).comp ((extendCode n).comp (Relay.machine o (turn n)))

theorem machine_ok (n : Nat) (o : Command) (w : Tape) :
    (machine n o).run w=load n o w := by
  rw [machine,Machine.combine,Machine.combine,stem_ok,extend_ok,Relay.machine_eq,load]

theorem delayed (n : Nat) (o : Command) : (machine n o).delayed :=
  ((raise_delayed.comp _).comp _).comp _

def t (n : Nat) := 4080+1870*n
def r (n : Nat) := 4120+1885*n
def steps (n : Nat) := 6102+2020*n
def duration (n : Nat) := 6940+2020*n
def carry (c n : Nat) := ahead (Relay.positive c).toNat n

def Active (n : Nat) (o : Command) (c : Nat) (w : Tape) (x : Row) := Ready c (load n o w) x

variable {x : Row} {w : Tape} {n c : Nat} {o : Command}

theorem Active.returning (h : Active n o c w x) :
    Relay.ReadyAt o (turn n) (carry c n) w (atTime x (t n) (r n)) := by
  have a := grow (n:=n) (readBack (n:=n) h)
  rw [←Schedule.join,show handoff n+820*n=t n by unfold handoff t;omega,
    show input n+940*n=r n by unfold input r;omega] at a
  exact a

theorem flag (c n : Nat) : Relay.positive (carry c n)=Relay.positive c := by
  by_cases e : c=0 <;> simp [Relay.positive,carry,ahead,e]

theorem arrival (n : Nat) :
    t n+Relay.tick (turn n)+1=steps n ∧
    ↑(t n)-(r n:Int)+Relay.site (turn n)=149 := by
  unfold t r Relay.tick Relay.site turn steps
  omega

theorem Active.gate (h : Active n o c w x) :
    run x (6101+2020*n) 148=(o.datum ^^ o.replace) ∧
    run x (6101+2020*n) 149=o.replace ∧
    run x (6101+2020*n) 150=Relay.positive c ∧
    run x (steps n) 149=o.result (Relay.positive c) := by
  obtain ⟨a,b,d⟩ := h.returning.inputs
  have e := h.returning.answer
  obtain ⟨f,g⟩ := arrival n
  have v : t n+Relay.tick (turn n)=6101+2020*n := by unfold steps at f;omega
  rw [later,v,show ↑(t n)-(r n:Int)+(Relay.site (turn n)-1)=148 by omega] at a
  rw [later,v,g] at b
  rw [later,v,show ↑(t n)-(r n:Int)+(Relay.site (turn n)+1)=150 by omega,flag] at d
  rw [later,←Nat.add_assoc,f,g,flag] at e
  exact ⟨a,b,d,e⟩

theorem Active.left (h : Active n o c w x) :
    Left (run x (steps n)) 148 (arm w) := by
  intro i
  have e := h.returning.output i
  obtain ⟨f,g⟩ := arrival n
  rw [later,←Nat.add_assoc,f,show ↑(t n)-(r n:Int)+(Relay.site (turn n)-1-i)=148-i by omega] at e
  exact e

theorem Active.next (h : Active n o c w x) :
    Ready (Relay.target o c) w (run x (duration n)) := by
  have e := h.returning.after
  rw [←Schedule.join,Relay.target,flag,
    show t n+Relay.duration (turn n)=duration n by unfold t Relay.duration turn duration;omega,
    show r n+Relay.cost (turn n)=duration n by unfold r Relay.cost turn duration;omega,
    show atTime x (duration n) (duration n)=run x (duration n) by
      funext j;rw [Schedule.site,Int.sub_self,Int.zero_add]] at e
  exact e

theorem Active.edit (h : Active n o c w x) (b : Bool) :
    Ready b.toNat w (run (applyBit (run x (steps n)) 149 b) 838) := by
  have e := boot_test (j:=149) h.left b
  rw [resumed,show (149:Int)-149=0 by decide] at e
  have v (z : Row) : shift z 0=z := by funext i;rw [shift,Int.add_zero]
  rwa [v] at e

end Rule30.Rotor.Front.Pair.Compass.Port.Trip
