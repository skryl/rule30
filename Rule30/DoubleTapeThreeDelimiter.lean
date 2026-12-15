import Rule30.DoubleTapeThreeAlarm

/-!
One extra raw site identifies the pair of successive keys (0,1).
On every return the background OR at the seam has applied an even
number of toggles to this site. The future pin is already literal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler
set_option Elab.async false

variable {x : Row} {k : Key} {q z : State} {i t : Nat} {s : Script}

theorem Drive.future (d : Drive x k) (h : Mode x q) :
    run x 404 (-3)=x (-407) := by
  have v (u : Nat) (le : u≤404) :
      (frame x u (-407) ^^ stock u (-407))=(x (-407) ^^ stock 0 (-407)) := by
    induction u with
    | zero => rw [Ruler.origin]
    | succ u ih =>
      rw [Ruler.add,tick,stock.next,show (-407:Int)+1= -406 by decide,
        show (-407:Int)+2= -405 by decide,(d.border h u (by omega)).2]
      exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide)
        _ _ _ |>.trans (ih (by omega))
  have e := v 404 (by decide)
  rw [frame,show (-407:Int)+↑(404:Nat)= -3 by decide,
    show stock 404 (-407)=stock 0 (-407) by decide] at e
  exact (show ∀ a b c : Bool, (a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ e

theorem Drive.one (d : Drive x k) : x (-3)=false ↔ k=1 := by
  rw [d _ (by decide) (by decide)]
  exact (show ∀ a : Key, card a (-3)=false ↔ a=1 by decide) k

theorem Live.future (h : Live x s i q) : x (-407)=false ↔ s (i+1)=1 := by
  rw [←h.lower.drive.future h.2,h.next.lower.drive.one]

def bell (z : State) : Detector :=
  ⟨-407,false::(alarm 0 z).pattern,by simp⟩

theorem bell.hit :
    (bell z).fires x ↔ x (-407)=false ∧ (alarm 0 z).fires x := by
  constructor
  · intro f
    refine ⟨f ⟨0,by simp [bell]⟩,?_⟩
    intro j
    have a := j.isLt
    have v := f ⟨j.val+1,by simp only [bell,List.length_cons];omega⟩
    simp only [bell,List.get_eq_getElem,List.getElem_cons_succ] at v
    rw [show (-407:Int)+↑(j.val+1:Nat)= -406+↑j.val by omega] at v
    exact v
  rintro ⟨f,a⟩ j
  rcases j with ⟨j,lt⟩
  cases j with
  | zero => exact f
  | succ j =>
    simp only [bell,List.length_cons] at lt
    have v := a ⟨j,by omega⟩
    simp only [bell,List.get_eq_getElem,List.getElem_cons_succ]
    rw [show (-407:Int)+↑(j+1:Nat)= -406+↑j by omega]
    exact v

theorem Live.bell (h : Live x s 0 q) (z : State) (t : Nat) :
    (Three.bell z).fires (run x t) ↔
      ∃ n, t=404*n ∧ s n=0 ∧ s (n+1)=1 ∧ state s q n=z := by
  rw [bell.hit,h.detect]
  constructor
  · rintro ⟨v,n,rfl,a,b⟩
    exact ⟨n,rfl,a,(h.advance n).future.mp v,b⟩
  rintro ⟨n,rfl,a,b,c⟩
  exact ⟨(h.advance n).future.mpr b,n,rfl,a,c⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
