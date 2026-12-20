import Rule30.LampStopBorrowToggleContact
import Rule30.LampStopBorrowToggleAdd

/-! Change only the generated state at site −10, 46 ticks after the
start of a toggle. Every later record follows the opposite execution.
There is no change to its future program. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

namespace Contact
open HiddenTile.Relay (put)

def atPin (x : Row) (k : Nat) := run x (96*k+46)
def flip (x : Row) (k : Nat) := put (atPin x k) (-10) (!(atPin x k (-10)))

variable {f : Program} {s : Bool} {x : Row} {k : Nat}

theorem opposite (f : Program) (s : Bool) (k : Nat) :
    value f (!s) k=(!(value f s k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [value,value,ih]
    cases value f s k <;> cases f k <;> rfl

theorem atTwo (f : Program) (s : Bool) (g : f k=true) :
    record f s (4*k+2)=pulse true (value f s k) 1 := by
  rw [show 4*k+2=4*k+(1:Fin 4).val+1 by simp,Watch.next_record,g]

theorem pin (h : Fits x (board f s)) (g : f k=true) : atPin x k (-10)=value f s k := by
  have u := Toggle.read h (4*k+2)
  rw [show 24*(4*k+2)=96*k+46+2 by omega,run_add,atTwo f s g] at u
  exact bit u

theorem switchedAt (h : Fits x (board f s)) (g : f k=true) :
    Fits (run (flip x k) 2)
      (face (record f (!s) (4*k+2)) (stock (tape f) (4*k+2))) := by
  have u := execute h (4*k+2)
  rw [show 24*(4*k+2)=96*k+46+2 by omega,run_add,atTwo f s g] at u
  rw [atTwo f (!s) g,opposite,flip,pin h g]
  exact replace u _

theorem follows (h : Fits x (board f s)) (g : f k=true) (n : Nat) :
    Fits (run (flip x k) (2+24*n))
      (face (record f (!s) (4*k+2+n)) (stock (tape f) (4*k+2+n))) := by
  induction n with
  | zero => exact switchedAt h g
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,run_add]
    exact step (fun i l => (ih i l).trans ((aligned f (!s)).join _ i l)) (legal f (!s) _)

theorem continuation (h : Fits x (board f s)) (g : f k=true) (n : Nat) :
    Fits (run (flip x k) (2+24*n)) (run (board f (!s)) (96*k+48+24*n)) := by
  have alt : Fits (board f (!s)) (board f (!s)) := fun _ _ => rfl
  intro i l
  rw [follows h g n i l,show 96*k+48+24*n=24*(4*k+2+n) by omega,execute alt _ i l]

theorem redirects (h : Fits x (board f s)) (g : f k=true) (n : Nat) :
    run (flip x k) (50+96*n) (-19)=(!(run x (96*(k+1+n)) (-19))) ∧
    run (flip x k) (50+96*n) (-39)=f (k+1+n) := by
  have a := continuation h g (2+4*n)
  rw [show 2+24*(2+4*n)=50+96*n by omega,
    show 96*k+48+24*(2+4*n)=96*(k+1+n) by omega] at a
  have v : Fits (board f (!s)) (board f (!s)) := fun _ _ => rfl
  rw [a _ (by decide),a (-39) (by decide),register h,register v,operand v,opposite]
  trivial

theorem carry (h : Fits x (board f s)) (g : f k=true) :
    run (flip x k) 2 (-8)=(!(run x (96*k+48) (-8))) := by
  have v : Fits (board f (!s)) (board f (!s)) := fun _ _ => rfl
  have q := continuation h g 0 (-8) (by decide)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,(overflow v k).1,g,Bool.and_true,opposite] at q
  rw [q,(overflow h k).1,g,Bool.and_true]

end Contact
end Rule30.LampStop.Borrow.Toggle
