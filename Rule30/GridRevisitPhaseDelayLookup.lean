import Rule30.GridRevisitPhaseDelayJump

/-!
Indirect lookup. The address is computed in flight from the first
selected slot and all earlier product operands, independently of the
western table. Each entry contains a literal and one of four unary
operations. The literal is the first stationary report. The operation
then acts on that exact cell. Later entries arrive in order on the
same orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Jump
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Unary (Program Op eval skip)
open Seek (Bits Initial selected)
open Scan (Launched Mark)

def literal (d : Bool) : Op := if d then .one else .zero
def table (d : Bits) (u : Program) : Program := fun i =>
  if i%2=0 then u (i/2) else literal (d (i/2+1))

theorem select_op (d : Bits) (u : Program) (k : Nat) : table d u (2*k)=u k := by
  rw [table,if_pos (by omega),show 2*k/2=k by omega]

theorem select_data (d : Bits) (u : Program) (k : Nat) (l : 0<k) :
    table d u (2*k-1)=literal (d k) := by
  rw [table,if_neg (by omega),show (2*k-1)/2+1=k by omega]

theorem entry (d : Bits) (u : Program) (k : Nat) (l : 0<k) :
    eval (table d u) true (2*k)=d k := by
  have e := select_data d u k l
  rw [show 2*k=2*k-1+1 by omega,eval,e]
  cases d k <;> rfl

theorem applied (d : Bits) (u : Program) (k : Nat) (l : 0<k) :
    eval (table d u) true (2*k+1)=(u k).apply (d k) := by
  rw [eval,entry _ _ _ l,select_op]

variable {x : Row} {v : Program} {a b f z d : Bits} {u : Program} {k : Nat}

theorem stream (h : Launched x 0 k (table d u)) (l : 0<k) (n : Nat) :
    run x (time k+7484*n) (-175-2482*↑n)=d (k+n) ∧
    run x (time k+7484*n+3742) (-1416-2482*↑n)=(u (k+n)).apply (d (k+n)) := by
  have g := live h (2*n)
  have w := live h (2*n+1)
  rw [show 3742*(2*n)=7484*n by omega,
    show (-175:Int)-1241*↑(2*n:Nat)= -175-2482*↑n by omega,
    show 2*k+2*n=2*(k+n) by omega,entry _ _ _ (by omega)] at g
  rw [show time k+3742*(2*n+1)=time k+7484*n+3742 by omega,
    show (-175:Int)-1241*↑(2*n+1:Nat)= -1416-2482*↑n by omega,
    show 2*k+(2*n+1)=2*(k+n)+1 by omega,applied _ _ _ (by omega)] at w
  exact ⟨g,w⟩

theorem reuse (h : Launched x 0 k (table d u)) (c : Bool) :
    run (put (run x (time k)) (-175) c) 3742 (-1416)=(u k).apply c := by
  have e := assign h c 1
  rw [eval,eval,skip,Nat.add_zero,select_op] at e
  exact e

/-- The address is positive and determined by the east alone. -/
theorem computed (a b : Bits) (k : Nat) :
    0<address a b k ∧ address a b k+Query.weight a b k=10+148*k := by
  have := Query.score a b k
  unfold address
  omega

theorem lookup (g : Initial f z k) (a b d : Bits) (u : Program) :
    let x := machine a b f z (table d u)
    let j := address a b k
    let t := time j
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d j) ∧
    (∀n,run x (t+7484*n) (-175-2482*↑n)=d (j+n) ∧
      run x (t+7484*n+3742) (-1416-2482*↑n)=(u (j+n)).apply (d (j+n))) ∧
    ∀c,run (put (run x t) (-175) c) 3742 (-1416)=(u j).apply c := by
  have h := active g a b (table d u)
  have l := (computed a b k).1
  have w := h.marked
  rw [entry _ _ _ l] at w
  exact ⟨w.1,w.2,stream h l,reuse h⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Jump
