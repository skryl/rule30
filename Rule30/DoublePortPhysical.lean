import Rule30.DoublePortRead
import Rule30.CompassSwitchProgram

/-!
Lift the finite port checks to infinite rows. A strip hypothesis
places no restriction on the cells below its first ray.
-/
namespace Rule30.Double
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)

namespace Port

variable {x : Row} {j : Int} {u : Port}

theorem run_step (h : Strip x j u.code) : Strip (frame x 64) j u.next.code := by
  rw [← u.step]
  exact h.after 64

theorem current (h : Strip x j u.code) :
    x (j+1)=u.p ∧ frame x 27 j=u.q := by
  refine ⟨(h 1).trans u.read.2,?_⟩
  simpa using (h.after 27 0).trans u.taps.2.2.2.2

theorem later (h : Strip x j u.code) (n : Nat) :
    Strip (frame x (64*n)) j (iterateSource next u n).code := by
  induction n generalizing x u with
  | zero => rw [Nat.mul_zero,origin,iterateSource];exact h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,add,iterateSource]
    exact ih (run_step h)

/-- Two computations with the same A and opposite B parity.
At each command the parity difference in C switches. -/
theorem alternating (u v : Port) (a : v.a=u.a) (b : v.p=(!u.p)) (n : Nat) :
    let x := iterateSource next u n
    let y := iterateSource next v n
    y.a=x.a ∧ y.p=(!x.p) ∧ (x.q ^^ y.q)=((u.q ^^ v.q) ^^ decide (n%2=1)) := by
  induction n generalizing u v with
  | zero => simp [iterateSource,a,b]
  | succ n ih =>
    have c : v.next.a=u.next.a := by simp only [next,a]
    have d : v.next.p=(!u.next.p) := by
      simp only [next,a,b]
      cases u.p <;> cases decide (u.a≠0) <;> rfl
    have e : (u.next.q ^^ v.next.q)=(!(u.q ^^ v.q)) := by
      simp only [next,debit,a,b]
      exact (show ∀ r s p m : Bool, ((r ^^ (p ^^ m)) ^^ (s ^^ ((!p) ^^ m)))=
        (!(r ^^ s)) by decide) _ _ _ _
    obtain ⟨f,g,l⟩ := ih _ _ c d
    dsimp only [iterateSource]
    refine ⟨f,g,?_⟩
    rw [l,e,show decide ((n+1)%2=1)=(!decide (n%2=1)) by
      by_cases hn : n%2=1 <;> simp [hn] <;> omega]
    exact (show ∀ r s : Bool, ((!r) ^^ s)=(r ^^ !s) by decide) _ _

end Port

namespace State

variable {x : Row} {j : Int}

theorem digits (s : State) (h : Strip x j s.code) :
    x (j+10)=s.a.val.testBit 0 ∧
    x (j+7)=s.a.val.testBit 1 ∧
    frame x 19 (j+4)=s.a.val.testBit 2 ∧
    frame x 10 (j+2)=s.a.val.testBit 3 := by
  obtain ⟨a,b,c,d,_⟩ := s.port.taps
  exact ⟨(h 10).trans a,(h 7).trans b,(h.after 19 4).trans c,(h.after 10 2).trans d⟩

theorem command (s : State) (h : Strip x j s.code) :
    x (j+1)=s.p ∧ frame x 27 j=s.q ∧ frame x 63 (j+1)=s.p ∧
    (frame x 63 (j+2) || frame x 63 (j+3))=decide (s.a≠0) ∧
    frame x 64 (j+1)=s.next.p ∧ frame x 91 j=s.next.q ∧
    Strip (frame x 64) j s.next.code := by
  obtain ⟨p,q⟩ := Port.current (u:=s.port) h
  obtain ⟨b,_,_,g⟩ := s.gate
  have a := h.after 63
  have r : Strip (frame x 64) j s.next.code := by
    rw [← s.step]
    exact h.after 64
  obtain ⟨p',q'⟩ := Port.current (u:=s.next.port) r
  rw [← add] at q'
  refine ⟨p,q,(a 1).trans b,?_,p',q',r⟩
  exact (congr (congrArg Bool.or (a 2)) (a 3)).trans g

end State
end Rule30.Double
