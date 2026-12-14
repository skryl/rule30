import Rule30.CompassEastCommand
import Rule30.CompassWriteEnd

/-!
A selected unary operation delivers the actual data bit to any
requested destination k−155. The next register and its entire
continuation are restored in the same format at that destination.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Relay
open Ruler
open Motion (Tape Left)
open Wake.Write (Command)
open Schedule (atTime)
open FiniteDriver (Machine)

def duration (k : Nat) := 910+10*k
def cost (k : Nat) := 1065+9*k
def travel (k : Nat) : Int := k-155
def target (o : Command) (c : Nat) := (o.result (positive c)).toNat

variable {o : Command} {x : Row} {k c : Nat} {w : Tape} {t : Nat}

theorem ReadyAt.columns (h : ReadyAt o k c w x) (le : t≤tick k+1) (d : Nat) :
    frame x t (ray k-1-d)=column o k w (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [origin,show ray k-1-d= -1-↑(size k+d:Nat) by unfold size ray;omega,h.2,
      issue,if_neg (by omega),show size k+d-size k=d by omega]
  | succ t ih =>
    have prev (n : Nat) : frame x t (ray k+1-n)=column o k w n t := by
      match n with
      | 0 => rw [Int.natCast_zero,Int.sub_zero,column,h.middle (by omega)]
      | 1 => rw [Int.natCast_one,Int.add_sub_cancel,column,h.lower (by omega)]
      | n+2 =>
        rw [show ray k+1-↑(n+2:Nat)=ray k-1-n by omega]
        exact ih (by omega) n
    rw [add,Rotor.tick,ih (by omega),show ray k-1-d+1=ray k+1-↑(d+1:Nat) by omega,
      show ray k-1-d+2=ray k+1-d by omega,prev,prev]
    conv => rhs;rw [column,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [column]

theorem ReadyAt.output (h : ReadyAt o k c w x) :
    Left (run x (tick k+1)) (site k-1) (arm w) := by
  intro d
  have e := h.columns (t:=tick k+1) (Nat.le_refl _) d
  rw [column,Dispatch.makeColumn.end_at,frame,
    show ray k-1-d+↑(tick k+1:Nat)=site k-1-d by unfold ray tick site;omega] at e
  exact e

theorem clock (k : Nat) : duration k=tick k+1+838 := by unfold duration tick;omega

theorem scheduled (x : Row) (k : Nat) :
    atTime x (duration k) (cost k)=shift (run x (duration k)) (travel k) := by
  funext j
  rw [Schedule.site,shift]
  congr 1
  unfold cost duration travel
  omega

theorem ReadyAt.next (h : ReadyAt o k c w x) :
    Ready (target o c) w (shift (run x (duration k)) (travel k)) := by
  have e := boot (j:=site k) h.output
  rw [h.answer,resumed,←run_add,←clock,show site k-149=travel k by unfold site travel;omega] at e
  exact e

theorem ReadyAt.after (h : ReadyAt o k c w x) :
    Ready (target o c) w (atTime x (duration k) (cost k)) := by
  rw [scheduled]
  exact h.next

theorem ReadyAt.change (h : ReadyAt o k c w x) (b : Bool) :
    let y := applyBit (run x (tick k+1)) (site k) b
    Ready b.toNat w (shift (run y 838) (travel k)) := by
  have e := boot_test (j:=site k) h.output b
  rw [resumed,show site k-149=travel k by unfold site travel;omega] at e
  exact e

def machine (o : Command) (k : Nat) :=
  (Machine.delay (header o k) (size k)).comp
    ((Driver.rewind (low o k) (mid o k) (tick k+1)).comp Driver.armCode)

theorem delayed (o : Command) (k : Nat) : (machine o k).delayed :=
  (Machine.delay_pos _ (show 0<size k by unfold size;omega)).comp _

theorem machine_eq (o : Command) (k : Nat) (w : Tape) : (machine o k).run w=issue o k w := by
  have e := Driver.realize (column o k w) (arm w) (tick k+1) (fun i => by rw [column])
  rw [show column o k w 0=mid o k by rw [column],
    show column o k w 1=low o k by rw [column]] at e
  rw [machine,Machine.combine,Machine.combine,Driver.arm_ok,e]
  funext d
  rw [Machine.delay_ok,issue]

theorem atRest (h : ReadyAt o 155 c w x) : Ready (target o c) w (run x 2460) := by
  have e := h.next
  rw [show travel 155=0 by decide,show shift (run x (duration 155)) 0=run x 2460 by
      funext j;rw [shift,Int.add_zero];rfl] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Port.Relay
