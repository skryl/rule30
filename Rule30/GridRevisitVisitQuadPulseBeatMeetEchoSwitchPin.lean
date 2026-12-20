import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitchRecover

/-!
The command becomes one independently writable live cell. At any positive count a replacement of this cell, without any other change, controls whether the complete count or one unit reaches the next stage.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch
open Twin.Stage

variable {x y s : Tape} {n i : Nat} {b : Bool}

theorem preserve (hn : 2≤n) (a : Running x n (4*i) true) (d : drop x n=data false s) :
    Future (steps x 192) (n+354) ((stack (4*(i+1))).reverse++fence) ∧
    drop (steps x 192) (n+354)=s := by
  change drop x n=prefixTape Reset.route (reserve 16 s) at d
  have t : drop (steps x (12*(4*i))) n=
      prefixTape Reset.route (fillTrace (stack (4*i)) (reserve 16 s)) := by
    rw [Repeat.before,show trace _ _ _=_ from a.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨p,r⟩ := packet (Reset.recode true) hn a.mark t
  have g : Distance x (n+Field.width Reset.route) (20+4*i) := by
    rw [Distance,Nat.add_comm 20 (4*i),Nat.mul_add,steps_add,Nat.add_comm (12*(4*i)),
      Profile.join,reverse_cancel,show trace _ _ _=_ from p,Field.across a.pulses t,
      Nat.add_comm (4*i) 20,append_train]
  rw [show Field.width Reset.route=354 by rfl] at g r
  rw [show 20+4*i=16+4*(i+1) by omega] at g
  obtain ⟨u,v⟩ := g.split
  refine ⟨v.future.join ?_,?_⟩
  · rw [List.length_reverse,stack,Field.train_size,←steps_add,
      show 12*16+12*(4*(i+1))=12*(4*i)+12*20 by omega,steps_add]
    exact r.future
  have e : drop x (n+354)=reserve 16 s := Field.endStock d
  rw [Repeat.before,show trace (steps x 192) _ 192=stack 16 from u,e,reserve,Repeat.packed]

theorem operate (hn : 2≤n) (a : Running x n (4*i) true) (d : drop x n=data b s) :
    Future (steps x 192) (n+354) (result b (i+1)) ∧ drop (steps x 192) (n+354)=s := by
  cases b with
  | false => exact preserve hn a d
  | true =>
    rw [show result true (i+1)=(stack 4).reverse++fence by
          simp only [result,number,mode,if_true,Nat.min_eq_right (show 1≤i+1 by omega)];rfl]
    exact positive hn a d

theorem set (hn : 2≤n) (a : Running x n (4*i) true) (d : drop x n=data b s) (z : Bool) :
    let y := RingScan.replace x n z
    Future (steps y 192) (n+354) (result z (i+1)) ∧ drop (steps y 192) (n+354)=s := by
  let y := RingScan.replace x n z
  have t : Future x n ((stack (4*i)).reverse++Field.register true) := by
    apply a.pulses.future.join
    rw [List.length_reverse,stack,train_size]
    exact a.mark.future
  have k : ∀r<n,x r=y r := fun r l => (if_neg (by omega : r≠n)).symm
  obtain ⟨p,v⟩ := Live.split (Race.Guard.agree hn t k)
  rw [Fifteen.At,stack,Field.train_size] at p
  rw [stack,Field.train_size] at v
  have g : drop y n=data z s := by
    funext j
    by_cases q : j=0
    · subst j;rw [drop,Nat.add_zero];simp only [y,RingScan.replace,if_true]
      cases z <;> rfl
    rw [drop,show y (n+j)=x (n+j) from if_neg (by omega : n+j≠n)]
    refine (congrFun d j).trans ?_
    have e : data false s j=data true s j := by
      by_cases a : data false s j=data true s j
      · exact a
      exact False.elim (q ((independent s j).mp a))
    cases b <;> cases z <;> first | rfl | exact e | exact e.symm
  exact operate hn ⟨p,⟨v⟩⟩ g

theorem select (hn : 2≤n) (h : Future x n ((stack (4*(i+1))).reverse++fence))
    (d : drop x n=load b s) (z : Bool) :
    let y := RingScan.replace (steps x 216) (n+278) z
    Future (steps y 192) (n+632) (result z (i+1)) ∧ drop (steps y 192) (n+632)=s := by
  obtain ⟨a,e⟩ := active (s:=data b s) hn h d
  rw [show n+632=n+278+354 by omega]
  exact set (by omega) a e z

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch

end Rule30.Grid.Revisit.Visit
