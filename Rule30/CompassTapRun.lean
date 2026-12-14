import Rule30.CompassTap

/-!
The changing sample becomes a live counter. The same continuation
may follow any tap, irrespective of the value or the wake.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Palette
open Ruler
open Motion (Tape Left)
open Schedule (atTime)
open Wake.Write (Command)

def time (n : Nat) := 1063+10*n
def cost (n : Nat) := 989+9*n
def turn (n : Nat) := 81+119*n

variable {x : Row} {n u : Nat} {w : Tape} {o : Command}

theorem Active.columns (h : Active n w x) (le : u≤tick n+5) (i : Nat) :
    frame x u (ray n-1-i)=column n w (i+2) u := by
  induction u generalizing i with
  | zero =>
    rw [origin,show ray n-1-i= -1-↑(length n+i:Nat) by unfold length ray;omega,h.2,
      load,if_neg (by omega),show length n+i-length n=i by omega]
  | succ u ih =>
    have prev (j : Nat) : frame x u (ray n+1-j)=column n w j u := by
      match j with
      | 0 =>
        rw [Int.natCast_zero,Int.sub_zero,column]
        exact h.side (i:=1) (by decide) (by omega)
      | 1 =>
        rw [Int.natCast_one,Int.add_sub_cancel,column,show ray n=ray n+↑(0:Nat) by omega]
        exact h.side (i:=0) (by decide) (by omega)
      | j+2 =>
        rw [show ray n+1-↑(j+2:Nat)=ray n-1-j by omega]
        exact ih (by omega) j
    rw [add,Rotor.tick,ih (by omega),show ray n-1-i+1=ray n+1-↑(i+1:Nat) by omega,
      show ray n-1-i+2=ray n+1-i by omega,prev,prev]
    conv => rhs;rw [column,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [column]

theorem Active.output (h : Active n w x) :
    Left (run x (tick n+5)) (site n-1) (arm w) := by
  intro i
  have e := h.columns (u:=tick n+5) (Nat.le_refl _) i
  rw [column,Dispatch.makeColumn.end_at,frame,
    show ray n-1-i+↑(tick n+5:Nat)=site n-1-i by unfold ray tick site;omega] at e
  exact e

theorem Active.write (h : Active n w x) :
    Ready (answer x n).toNat w (atTime x (time n) (cost n)) := by
  have e := boot (j:=site n) h.output
  rw [h.inputs.2.2.2,resumed,←run_add,
    show tick n+5+838=time n by unfold tick time;omega] at e
  rw [show atTime x (time n) (cost n)=shift (run x (time n)) (site n-149) by
    funext j;rw [Schedule.site,shift];congr 1;unfold time cost site;omega]
  exact e

def prepare (n : Nat) (o : Command) (w : Tape) :=
  load n (Trip.extend n (Relay.issue o (turn n) w))

def driver (n : Nat) (o : Command) :=
  (machine n).comp ((Trip.extendCode n).comp (Relay.machine o (turn n)))

theorem driver_ok (n : Nat) (o : Command) (w : Tape) :
    (driver n o).run w=prepare n o w := by
  rw [driver,FiniteDriver.Machine.combine,FiniteDriver.Machine.combine,
    machine_ok,Trip.extend_ok,Relay.machine_eq,prepare]

def ReadyAt (n : Nat) (o : Command) (w : Tape) (x : Row) :=
  Ready 1 (prepare n o w) x

def t (n : Nat) := 1063+830*n
def r (n : Nat) := 989+949*n
def duration (n : Nat) := 2783+2020*n
def steps (n : Nat) := 1945+2020*n

theorem ReadyAt.returning (h : ReadyAt n o w x) :
    Relay.ReadyAt o (turn n) (Trip.ahead (answer x n).toNat n) w
      (atTime x (t n) (r n)) := by
  have a := Trip.grow (n:=n) (Active.write (n:=n) h)
  rw [←Schedule.join,show time n+820*n=t n by unfold t time;omega,
    show cost n+940*n=r n by unfold r cost;omega] at a
  exact a

theorem flag (b : Bool) (n : Nat) :
    Relay.positive (Trip.ahead b.toNat n)=b := by
  cases b <;> simp [Relay.positive,Trip.ahead]

theorem ReadyAt.gate (h : ReadyAt n o w x) :
    run x (steps n-1) 150=answer x n ∧
    run x (steps n) 149=o.result (answer x n) := by
  have a := h.returning.inputs.2.2
  have b := h.returning.answer
  have v : t n+Relay.tick (turn n)=1944+2020*n := by unfold t Relay.tick turn;omega
  have z : ↑(t n)-(r n:Int)+Relay.site (turn n)=149 := by unfold t r Relay.site turn;omega
  rw [Trip.later,v,show ↑(t n)-(r n:Int)+(Relay.site (turn n)+1)=150 by omega,flag] at a
  rw [Trip.later,←Nat.add_assoc,v,z,flag] at b
  rw [steps,show 1945+2020*n-1=1944+2020*n by omega]
  exact ⟨a,by rw [show 1945+2020*n=1944+2020*n+1 by omega];exact b⟩

theorem ReadyAt.next (h : ReadyAt n o w x) :
    Ready (o.result (answer x n)).toNat w (run x (duration n)) := by
  have a := h.returning.after
  rw [←Schedule.join,Relay.target,flag,
    show t n+Relay.duration (turn n)=duration n by unfold t Relay.duration turn duration;omega,
    show r n+Relay.cost (turn n)=duration n by unfold r Relay.cost turn duration;omega,
    show atTime x (duration n) (duration n)=run x (duration n) by
      funext j;rw [Schedule.site,Int.sub_self,Int.zero_add]] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Port.Palette
