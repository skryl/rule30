import Rule30.DoubleTapeThreePairClock

/-! A fixed 427-site detector for label 2 and the reserved
key pair. When the script ends, key 1 sees label 1. The departing
marker then excludes every further match at the same site. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

open Ruler
variable {x : Row} {s : Script} {q : State}

def watch : Detector := ⟨-407,false::(alarm 1 2).pattern,by simp⟩

set_option maxRecDepth 3000 in
theorem hit : watch.fires x ↔ x (-407)=false ∧ (alarm 1 2).fires x := by
  constructor
  · intro f
    refine ⟨f ⟨0,by simp [watch]⟩,?_⟩
    intro j
    have a := j.isLt
    have v := f ⟨j.val+1,by simp only [watch,List.length_cons];omega⟩
    simp only [watch,List.get_eq_getElem,List.getElem_cons_succ] at v
    rw [show (-407:Int)+↑(j.val+1:Nat)= -406+↑j.val by omega] at v
    exact v
  rintro ⟨f,a⟩ j
  rcases j with ⟨j,lt⟩
  cases j with
  | zero => exact f
  | succ j =>
    simp only [watch,List.length_cons] at lt
    have v := a ⟨j,by omega⟩
    simp only [watch,List.get_eq_getElem,List.getElem_cons_succ]
    rw [show (-407:Int)+↑(j+1:Nat)= -406+↑j by omega]
    exact v

theorem marked_hit (h : Live x s 0 q) (t : Nat) :
    watch.fires (run x t) ↔
      ∃ i, t=404*i ∧ s i=1 ∧ s (i+1)=1 ∧ state s q i=2 := by
  rw [hit,h.detect]
  constructor
  · rintro ⟨u,i,rfl,a,b⟩
    exact ⟨i,rfl,a,(h.advance i).future.mp u,b⟩
  rintro ⟨i,rfl,a,b,c⟩
  exact ⟨(h.advance i).future.mpr b,⟨i,rfl,a,c⟩⟩

private theorem away (e : Down x Finish.last) (m : Mode x 1)
    {t : Nat} (le : 303<t) (j : Int) (hi : j≤ -18) :
    run x t j=stock t (j-t) := by
  obtain ⟨d,eq⟩ := Finish.card_one e
  have h := (d.first m).1
  rw [eq,show lag 1 1=83 from rfl,show start 1 1=296 from rfl] at h
  let k := (t-83)/10+1
  have a := (h.right k).2 (t-83) (by unfold k;omega) (j-t)
    (by unfold k;omega)
  rw [←Ruler.add,show 83+(t-83)=t by omega,frame,Int.sub_add_cancel] at a
  exact a

private theorem different (p : Fin 101) :
    ¬∀ i : Fin 19, bit (59+i.val+10*p.val)=card 1 (-36+i.val) := by
  decide +revert +kernel

theorem silent (e : Down x Finish.last) (m : Mode x 1) (t : Nat) :
    ¬watch.fires (run x t) := by
  rw [hit,alarm.hit]
  rintro ⟨_,r,b⟩
  by_cases early : t≤303
  · have d := (Finish.card_one e).1
    have a := (d.during m early).gap early r
    by_cases z : t=0
    · subst t
      exact (by decide : (1:State)≠2) (m.unique b)
    let i : Fin 3 := ⟨t/101-1,by omega⟩
    exact d.offset (r:=1) m i (by rwa [show 101*(i.val+1)=t by dsimp [i];omega])
  apply different ⟨t%101,by omega⟩
  intro i
  have v := away e m (by omega : 303<t) (-36+i.val) (by omega)
  rw [r _ (by omega) (by omega),stock] at v
  exact (bit.same (by dsimp only;omega)).trans v.symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
