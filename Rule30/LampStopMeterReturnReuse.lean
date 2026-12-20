import Rule30.LampStopMeterReturnAlarm

/-!
One high operand is used in two directions. To the west it sets a
stationary site's all-time decision. To the east it becomes the high
argument in two later operations. Replacing that one operand changes
both uses and the next carry, leaving the argument and low bit intact.
-/
namespace Rule30.Grid.Revisit.Visit.Dispatch.Return
open ForwardLoom.Bobbin.Relay
open Rail Profile TwentyThree.ArrayBit.Parallel Field
open Machine.Finite.Beacon
set_option maxHeartbeats 19000000
set_option maxRecDepth 14000
set_option Elab.async false

variable {a j k : Nat} {accept d : Bool}

/-- Observation from the instant of handoff, in physical coordinates. -/
def later (y : Row) (j u r : Nat) :=
  run y (u-date j) (↑u-↑r+offset j)

structure Subsequent (y : Row) (j k : Nat) (d : Bool) : Prop where
  one : later y j (time (j+6089)+21) 35=d
  two : later y j (time (j+8192)+21) 35=d
  update : later y j (time (j+8192)+23) 35=(d ^^ odd (k+1))
  firstArg : later y j (time (j+6089)+10) 13=true
  secondArg : later y j (time (j+8192)+10) 13=false
  low : later y j (time (j+8192)+20) 33=odd (k+1)

private theorem after (a j u : Nat) (accept d : Bool) (l : date j≤u) :
    later (change a j accept d) j u 35=(d ^^ strip a (date j) 35 ^^ strip a u 35) ∧
    ∀r<35,later (change a j accept d) j u r=strip a u r := by
  let x := load a j accept
  have e : run x (date j) (pin j)=strip a (date j) 35 := by
    rw [←rays (accept:=accept) a j _ _ (by decide),
      show ↑(date j)-↑(35:Nat)+offset j=pin j by unfold offset;omega]
  by_cases q : d=strip a (date j) 35
  · have w : change a j accept d=run x (date j) := by
      funext i
      unfold change Machine.Finite.Beacon.Dispatch.set
      split
      · rename_i z;rw [z,e,q]
      rfl
    have eq (r : Nat) (v : r≤35) : later (change a j accept d) j u r=strip a u r := by
      rw [later,w,←run_add,Nat.add_sub_of_le l]
      exact rays _ _ _ _ v
    rw [q] at eq ⊢
    rw [Bool.xor_self,Bool.false_xor]
    exact ⟨eq _ (by decide),fun _ v => eq _ (by omega)⟩
  have w : d=(!run x (date j) (pin j)) := by
    rw [e]
    cases d <;> cases z : strip a (date j) 35 <;> simp_all
  have r := Rec.front x (date j) (pin j) (u-date j)
  dsimp only at r
  rw [show pin j+↑(u-date j:Nat)=↑u-↑(35:Nat)+offset j by unfold offset;omega,
    Nat.add_sub_of_le l] at r
  rw [w]
  constructor
  · rw [later,e,show (!strip a (date j) 35 ^^ strip a (date j) 35)=true by
      cases strip a (date j) 35 <;> decide, Bool.true_xor,←rays (accept:=accept) a j u _ (by decide)]
    rw [←e]
    exact r.1
  intro i t
  exact (r.2 (↑u-↑i+offset j) (by omega)).trans (rays _ _ _ _ (by omega))

theorem doubleUse (h : a+17+j=sum false k) (d : Bool) :
    (Cap.hit (observation a j accept d) ↔ d=accept) ∧ Subsequent (change a j accept d) j k d := by
  have f := successive (a:=a) (j:=j+6089) (k:=k+1) (by
    simp only [sum,which,Bool.false_eq_true,if_false,if_true] at *;omega)
  rw [show j+6089+2103=j+8192 by omega] at f
  obtain ⟨p,q,_⟩ := f
  have r (u : Nat) (l : date j≤u) := after a j u accept d l
  refine ⟨diagnostic h d,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [(r _ (by unfold date time;omega)).1,high h,p.high,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · rw [(r _ (by unfold date time;omega)).1,high h,q.high,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · rw [(r _ (by unfold date time;omega)).1,high h,q.highOut,(arithmetic _ false).2]
    simp [Bool.xor_assoc]
  · rw [(r _ (by unfold date time;omega)).2 _ (by decide),p.argument]
  · rw [(r _ (by unfold date time;omega)).2 _ (by decide),q.argument]
  rw [(r _ (by unfold date time;omega)).2 _ (by decide),q.low]

/-- No intervention. The west decision and later east operations read
one and the same Rule 30 cell. -/
theorem joint (h : a+17+j=sum false k) :
    let x := load a j accept
    let y := run x (date j)
    y (pin j)=(odd (k/2) ^^ odd k) ∧
    (Cap.rings x ↔ y (pin j)=accept) ∧ Subsequent y j k (y (pin j)) := by
  dsimp only
  refine ⟨(input h).trans (next k),(coupled h).1,?_⟩
  have q := (doubleUse (accept:=accept) h (run (load a j accept) (date j) (pin j))).2
  have w : change a j accept (run (load a j accept) (date j) (pin j))=run (load a j accept) (date j) := by
    funext i
    unfold change Machine.Finite.Beacon.Dispatch.set
    split
    · congr 1;omega
    rfl
  rwa [w] at q

end Rule30.Grid.Revisit.Visit.Dispatch.Return
