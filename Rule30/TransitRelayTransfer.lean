import Rule30.TransitRelayHigh

/-!
A dependence test at the common output. Change its value and
allow an arbitrary continuation to the left. The new bit reaches
the same decision time, selects whether to pass ray zero, and
enters the following evaluation. Only the unmodified rows carry
the stated invariant on the unbounded quotient.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open HeadContact (Reaches)

def route (d : Bits) := 3+256*d.wait

variable {x y : Row} {d : Bits}

theorem Merged.replace (m : Merged x d) (e : ∀ j>0, y j=x j) :
    Merged y {d with t := y 0} := by
  intro i
  cases i with
  | zero =>
    have h : ∀ a b c : Bool, (common ⟨a,b,c⟩).testBit 0=c := by decide
    exact (h _ _ _).symm
  | succ i =>
    have h : ∀ a b c t : Bool, common ⟨a,b,c⟩ >>> 1=common ⟨a,b,t⟩ >>> 1 := by decide
    have u : common d >>> 1=common {d with t:=y 0} >>> 1 := h _ _ _ _
    have g := congrArg (fun v => Nat.testBit v i) u
    simp only [Nat.testBit_shiftRight,Nat.add_comm 1] at g
    rw [e _ (by omega),Panel.cell m _ (by omega)]
    simpa using g

private theorem pass (p : x 4=true) (h : Reaches x 4 4) :
    Reaches x 4 5 ↔ x 0=false := by
  rw [HeadContact.reaches_iff p] at h ⊢
  constructor
  · intro a;exact a _ (by decide) (by decide)
  intro a j lo hi
  by_cases e : j=0
  · rwa [e]
  exact h j (by omega) hi

/-- This compares two initializations at the gate output. It does
not insert a change into the ordinary autonomous computation. -/
theorem State.transfer (s : State) (g : Gate) (y : Row)
    (right : ∀ j>0, y j=s.result g j) :
    let z := frame y (route s.bits)
    let b := y 0
    let e := {s.out g with t:=b}
    Ready (frame y (256-delay g)) g (e.turn.mix g) ∧
    event z=true ∧ z 0= !b ∧ (Reaches z 4 5 ↔ b=true) := by
  have m : Merged (s.result g) (s.out g) := (s.ready g).merge
  have a : frame (s.result g) (route s.bits)=frame (s.encode g) (time g s.bits) := by
    rw [result,← Ruler.add,route,time,Nat.add_assoc]
  let t := route s.bits
  let r := frame (s.result g) t
  let z := frame y t
  have same : ∀ j≥1, z j=r j := Ruler.same (a:=1) (fun j h => right j (by omega)) t
  have eval0 : r 0= !(s.result g 0) := by
    unfold r t
    rw [a,(s.release g).2.1]
    exact congrArg (!·) (congrArg Bits.t m.read).symm
  have test : z 0= !y 0 := by
    by_cases eq : y 0=s.result g 0
    · have h : ∀ j≥0, y j=s.result g j := by
        intro j lo
        by_cases e : j=0
        · rwa [e]
        exact right _ (by omega)
      exact (Ruler.same h t 0 (by decide)).trans (eval0.trans (by rw [eq]))
    have u : z 0≠r 0 := (Ruler.front ⟨eq,right⟩ t).1
    rw [eval0] at u
    exact (show ∀ a b c : Bool, a≠b → c≠ !b → c= !a by decide) _ _ _ eq u
  have seen : event z=true := by
    have h : stamp z 9=stamp r 9 := by
      unfold stamp
      congr 1
      funext i
      exact same _ (by omega)
    apply Eq.trans (b:=event r)
    · rw [event,event,beat,beat,h,same 1 (by decide),same 2 (by decide),same 3 (by decide)]
    unfold r t
    rw [a]
    exact (s.first g).2.1
  have p : z 4=true := by
    rw [same 4 (by decide)]
    unfold r t
    rw [a,time,s.sample]
    exact ((s.iter g s.bits.wait).ready g).merge.controls.1
  have open0 : Reaches z 4 4 := by
    rw [HeadContact.reaches_iff p]
    simp only [event,Bool.and_eq_true,Bool.not_eq_true'] at seen
    intro j lo hi
    rcases show j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl
    · exact seen.2
    · exact seen.1.2
    exact seen.1.1.2
  refine ⟨(m.replace right).back g,seen,test,?_⟩
  change Reaches z 4 5 ↔ y 0=true
  rw [pass p open0,test]
  simp

end Rule30.Transit.Relay
