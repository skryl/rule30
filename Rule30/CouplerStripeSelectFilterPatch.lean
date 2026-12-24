import Rule30.CouplerStripeSelectFilterMount

/-! A single finite patch with the same period-28 west and blank east for all program lengths, register widths and inputs. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap span installed)
open Rule30.WriteChain.Bank

def trim (xs : List Op) (n : Nat) := (Degree.choose 0 n+4-(66*xs.length+67)%4)%4
def date (xs : List Op) (n : Nat) := ticks xs (trim xs n)
def offset (xs : List Op) (n : Nat) := move (date xs n) n
def pin (xs : List Op) (n : Nat) := Latch.pos (entry (trim xs n)) xs-offset xs n

def patch (xs : List Op) (n : Nat) (w : Nat → Bool) (s : State) :=
  mount (date xs n) n w (feed xs (trim xs n) (false,false)) (feed xs (trim xs n) s)

theorem tune (xs : List Op) (n : Nat) :
    trim xs n<4 ∧ date xs n%4=Degree.choose 0 n%4 := by
  unfold date ticks leave trim
  omega

theorem portReady (xs : List Op) (n : Nat) (w : Nat → Bool) (s : State) :
    let z := Latch.result xs s
    Query.At (patch xs n w s) (date xs n) n w z.1 false z.2 := by
  have l := (tune xs n).1
  exact enter w n (safe (start xs _ s) (start xs _ (false,false)) l)
    (transfer (start xs _ s) l)

private theorem pastTail {x : Row} {k : Nat} (t : Nat)
    (h : Commands.Tail (ray x t) k t) : Commands.Tail x (k+t) 0 := by
  induction t generalizing k with
  | zero => rw [show ray x 0=x by funext i;simp [ray,Rule30.run]] at h;exact h
  | succ t ih =>
    rw [Carrier.add] at h
    have a := ih (Commands.restore h)
    rw [show k+(t+1)=k+1+t by omega]
    exact a

theorem west {x : Row} {t n : Nat} {w : Nat → Bool} {a b : Bool}
    (p : Query.At x t n w a false b) (i : Int) (l : i≤ -28*↑t) :
    x i=Carrier.background i := by
  have r := Query.room n
  have a : Commands.Tail (ray x t) 0 t := by
    intro j _
    rw [p.past _ (by omega),
      Strip.Head.Train.Compare.Order.Bridge.Bank.defect.1.after _ _ (by omega),
      Strip.Head.Train.Compare.Order.Bridge.Bank.aligned]
    rfl
  have b := pastTail t a (-i).toNat (by omega)
  simpa only [Commands.edge,ray,Int.natCast_zero,Int.sub_zero,Rule30.run,
    show -↑(-i).toNat=i by omega] using b

theorem read (xs : List Op) (n : Nat) (w : Nat → Bool) (s : State)
    (u : Nat) (i : Int) (l : 0<i) :
    right (patch xs n w s) u (i-offset xs n)=right (feed xs (trim xs n) s) u i :=
  high _ _ _ _ _ _ _ l

theorem finite (xs : List Op) (n : Nat) (w : Nat → Bool) (s : State) (i : Int) :
    (i≤ -28*↑(date xs n) → patch xs n w s i=Carrier.background i) ∧
    (pin xs n+3<i → patch xs n w s i=false) := by
  refine ⟨west (portReady xs n w s) i,?_⟩
  intro h
  unfold pin at h
  have a : 0<Latch.pos (entry (trim xs n)) xs := by unfold Latch.pos entry;omega
  have r := read xs n w s 0 (i+offset xs n) (by omega)
  rw [Switch.Register.start,Switch.Register.start,Int.add_sub_cancel] at r
  rw [r]
  exact Latch.finite _ _ _ _ _ (Or.inr (by omega))

end Rule30.WriteChain.Select.Filter
