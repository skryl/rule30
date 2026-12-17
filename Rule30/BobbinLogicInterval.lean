import Rule30.BobbinLogicAccounting
import Rule30.BobbinLogicActual

/-! Account for actual high heads over a phase-four sweep.
The formats need only describe the source tape at the chosen
command boundaries. The intervening binary queue is unrestricted. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

theorem paid.add (w : Word) (t i j : Nat) :
    paid w t (i+j)=paid w t i+paid w (t+i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,paid,ih,paid,Nat.add_assoc,Nat.add_assoc]

/-- Cumulative count and actual high-pop cost over n source commands. -/
def totalPaid (w : Word) (clock : Nat → Nat) (i : Nat) := paid w 0 (clock i)
def expense (w : Word) (clock : Nat → Nat) (t n : Nat) :=
  paid w (clock t) (clock (t+n)-clock t)

variable {P : Word} {x : CTS.Config (Shape.table P)}
  {w : Word} {f : Nat → Layout} {clock : Nat → Nat} {pool : List Layout}

theorem Recording.ordered (h : Recording x w f clock) {i j : Nat} (l : i≤j) :
    clock i≤clock j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h.dates _)

theorem Recording.add (h : Recording x w f clock) {i j : Nat} (l : i≤j) :
    totalPaid w clock j=totalPaid w clock i+paid w (clock i) (clock j-clock i) := by
  have a := paid.add w 0 (clock i) (clock j-clock i)
  rw [Nat.add_sub_of_le (h.ordered l),Nat.zero_add] at a
  exact a

theorem Recording.mono (h : Recording x w f clock) {i j : Nat} (l : i≤j) :
    totalPaid w clock i≤totalPaid w clock j := by
  rw [h.add l];omega

theorem Recording.interval (h : Recording x w f clock) {i j : Nat} (l : i≤j) :
    Shift (shown x f i) (shown x f j) (totalPaid w clock j-totalPaid w clock i) := by
  have q := paid.shift w (clock i) (clock j-clock i)
  rw [Nat.add_sub_of_le (h.ordered l),h.displays,h.displays] at q
  rw [h.add l,Nat.add_sub_cancel_left]
  exact q

theorem Recording.book (h : Recording x w f clock) (p : P≠[])
    (t : Nat) (b : Bool) (u : Word)
    (atStart : iterateSource CTS.next x t=state P (b::u) []) :
    Ledger P u (fun i => f (t+8*(i+1))) (fun i => totalPaid w clock (t+8*(i+1))) := by
  intro a v z split room same
  let j := t+8*(a.length+1)
  have launch : iterateSource CTS.next x j=state P (v++z) (batch P (b::a)) := by
    rw [show j=t+8*(b::a).length by rfl,Code.plus,atStart,split,List.append_assoc,
      ←List.cons_append,segment,List.nil_append]
  have q := h.interval (Nat.le_add_right j (8*v.length))
  have s : t+8*(a.length+v.length+1)=j+8*v.length := by unfold j;omega
  dsimp only at same room
  rw [s] at same room
  rw [shown,shown,Code.plus _ j,launch,segment,←same] at q
  apply charge (f j) P v z (batch P (b::a)) _ (h.faithful j) (marked P _ p (by simp)) _ q
  unfold j at room ⊢
  omega

/-- Every reserved tail length R yields an inequality. Only the
fixed first letter, an incomplete block and the tail pay full weight
without either returning to a known format or consuming the tail. -/
theorem Recording.costBound (h : Recording x w f clock) (p : P≠[])
    (formats : ∀i,f i∈pool) (t : Nat) (u : Word)
    (atStart : iterateSource CTS.next x t=state P u []) (R : Nat) :
    R*weight P u ≤ R*(3*u.length+(R+block P pool.length+1)*(P.length+1))+
      expense w clock t (8*u.length)*(block P pool.length*(P.length+1)) := by
  cases u with
  | nil => simp [weight]
  | cons b u =>
    have q := ledger pool _ _ _ _ R (fun i _ => formats (t+8*(i+1)))
      (fun _ _ l => h.mono (by omega)) (h.book p t b u atStart)
    have m := h.mono (Nat.le_add_right t (8*(0+1)))
    have j := h.add (Nat.le_add_right t (8*(u.length+1)))
    have a : totalPaid w clock (t+8*(u.length+1))-totalPaid w clock (t+8*(0+1)) ≤
        expense w clock t (8*(u.length+1)) := by
      unfold expense
      omega
    have d := Nat.mul_le_mul_left R (light P b)
    rw [List.length_cons,show b::u=[b]++u from rfl,weight_add,Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add d q)
    rw [←Nat.add_assoc,←Nat.mul_add]
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ a)
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul _ (P.length+1)]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
