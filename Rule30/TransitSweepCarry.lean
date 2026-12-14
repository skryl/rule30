import Rule30.TransitSweepScript

/-!
The two possible old target values coexist with identical trajectories
of every lower cell. Their physical answers stay opposite forever,
including on the common handoff delay. These are two visits on the
same orbit, without any change to a cell.
-/
namespace Rule30.Transit.Sweep
open Carrier (ray Agree)
open Wake (tap)

variable (d : Device) (n q : Nat)

theorem alternate (j : Nat) (h : d.settle (level n+j)≤moment d n q) (t : Nat) :
    let k := tap d.row d.a (level n+j)
    let X := ray d.row (moment d n q+t)
    let Y := ray d.row (moment d n (q+2^j)+t)
    Agree (k-1) Y X ∧ Y k= !X k := by
  let m := moment d n q
  have u := (d.stable h).later t
  rw [← Carrier.add] at u
  have e : moment d n (q+2^j)+t=moment d n q+t+2^(level n+j) := by
    rw [moment,moment,launch.add,period,← Nat.pow_add,Nat.add_right_comm]
  rw [e,Carrier.add _ (moment d n q+t)]
  have f := u.flip 0
  rw [Nat.zero_add,Wake.start] at f
  exact ⟨u.before,f⟩

theorem held (t : Nat) :
    let k := address d (n+1)
    let X := ray d.row (moment d n q+t)
    let Y := ray d.row (moment d n (q+4)+t)
    Agree (k-1) Y X ∧ Y k= !X k := by
  have e : d.settle (level n+2)≤moment d n q := by
    rw [← level.next]
    exact Nat.le_trans (start.ready d n) (Nat.le_add_right ..)
  rw [address,level.next]
  exact alternate d n q 2 e t

theorem handoff :
    let r := route d n q
    let k := address d (n+1)
    let t := moment d n q
    let t' := moment d n (q+4)
    let u := moment d (n+1) r
    let u' := moment d (n+1) (route d n (q+4))
    let y := output d n q
    t'=t+period (n+1) ∧ u'=u+period (n+1) ∧
      ray d.row (t+flight d n+1) k=y ∧ ray d.row (t'+flight d n+1) k= !y ∧
      ray d.row u k=y ∧ ray d.row u' k= !y := by
  have a := answer (start.ready d n) q
  have b := answer (start.ready d n) (q+4)
  have c (v : Nat) :
      ray d.row (moment d (n+1) (route d n v)) (address d (n+1))=output d n v :=
    (control (start.ready d (n+1)) _).symm.trans (pass d n v)
  have e : moment d n (q+4)=moment d n q+period (n+1) := by
    rw [moment,moment,launch.add,period.next]
  have f : output d n (q+4)= !output d n q := hit.flip d n _ q
  refine ⟨e,?_,a.symm,b.symm.trans f,c q,(c (q+4)).trans f⟩
  rw [timing,timing,e,show (q+4)%4=q%4 by omega,Nat.add_right_comm]

/-- Each stage reaches strictly farther right in the left-going
frame, and so does its physical receiving cell. -/
theorem unbounded (i : Nat) :
    d.a+↑(level n+2*i)≤address d (n+i) ∧
    address d (n+i)<address d (n+i+1) := by
  have a := Wake.tap.low d.live (level (n+i))
  have b := Wake.tap.next d.live (level (n+i))
  have c := Wake.tap.next d.live (level (n+i)+1)
  rw [show level (n+i)+1+1=level (n+i)+2 by omega] at c
  unfold address
  rw [level.next,show level n+2*i=level (n+i) by unfold level;omega]
  exact ⟨a,Int.lt_trans b c⟩

end Rule30.Transit.Sweep
