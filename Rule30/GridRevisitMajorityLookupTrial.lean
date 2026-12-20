import Rule30.GridRevisitMajorityLookupInject

/-!
Both intervention values drive the next raw OR result and the following increment's carry with no further changes.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Edge

theorem run_zero (h : Mark x n (Field.register b)) : Running x n 0 b := ⟨rfl,h⟩

theorem normal (h : Mark x n (wide b)) : Running x n 0 b := by
  apply run_zero
  cases b
  · have a : Future x n ((Field.register false).reverse.reverse++digits "121") := h.future
    exact ⟨(Live.split a).1⟩
  exact h

theorem tap (h : Mark x n (wide b)) (q : drop x n=load true a s) : steps x 5 n=b := by
  have e : x n=false := congrFun q 0
  rw [contact (held (normal h)),e]
  cases b <;> decide

theorem selected_or (hn : 2≤n) (h : Mark x n (wide b)) (q : drop x n=load true a s)
    (z : Bool) :
    let y := steps (press x n z) 163
    Running y (n+246) 0 (z || a) ∧ drop y (n+246)=fillTrace (stack 14) s := by
  by_cases l : z=b
  · subst z
    have eq : press x n b=steps x 5 := by
      funext i
      rw [press,RingScan.replace]
      split
      · subst i; exact (tap h q).symm
      rfl
    rw [eq,←steps_add]
    obtain ⟨p,t⟩ := pass hn (normal h) q
    rw [show output true a b=(b || a) by rfl] at p
    exact ⟨run_zero p.mark,by rw [Repeat.before,show trace _ _ _=stack _ from p.pulses,t]⟩
  rw [show z=(!b) by cases z <;> cases b <;> simp_all]
  obtain ⟨p,t⟩ := altered hn h.future q
  exact ⟨run_zero p,t⟩

theorem after_add (hn : 2≤n) (h : Running x n 0 b) (q : drop x n=tailOps s) :
    steps x 5 n=b ∧ steps x 9 n=true ∧ steps x 173 (n+246)=true ∧ steps x 177 (n+246)=(!b) := by
  have e : x n=false := congrFun q 0
  obtain ⟨u,r⟩ := Signed.pass hn (neg:=false) (a:=true) (s:=Signed.load true true s)
    (held h) q
  have y := held u
  rw [Signed.result _ _ _ (by simp [legal]),show 28+unit false true (number 0 b)=
      2*14+(b.toNat+1) by cases b <;> rfl] at y
  have d : x (n+246)=false := congrFun r 0
  rw [contact (held h),Script.second (held h),e,
    Script.probe (c:=14) y d,Script.probeTwo (c:=14) y d]
  cases b <;> decide

theorem trial (hn : 2≤n) (h : Mark x n (wide b)) (q : drop x n=load true a (tailOps s))
    (z : Bool) :
    let y := press x n z
    steps y 168 (n+246)=(z || a) ∧ steps y 172 (n+246)=true ∧
      steps y 336 (n+492)=true ∧ steps y 340 (n+492)=(!(z || a)) := by
  obtain ⟨p,r⟩ := selected_or hn h q z
  rw [tailOps,(Signed.panel false true false).shift,(Signed.panel true true false).shift] at r
  have d := after_add (by omega) p (s:=fillTrace (stack 14) s) r
  simp only [←steps_add] at d
  exact d

end Edge
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
