import Rule30.TwoFiveVelocityTile

/-! A Compass record approaching an arithmetic gate from the right.
At zero, the westward front changes ray −7549 on tick 6590.
The previous two-ray history is independent of all its trailing bits. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Packet Plan.Packed
open Ruler (frame)

private def tail (k : Nat) (q : Bool) :=
  join 1 30 861113758
    (join 1 25 Form.left.word (join 1 6 (Form.left.group.word k) q.toNat))

set_option maxHeartbeats 7000000 in
private theorem table (k : Fin 11) (q : Bool) (t : Fin 31) (j : Fin 2) :
    (Packet.evolve (tail k.val q) t.val).testBit j.val=
      (if t.val=30 then false else stock t.val (-30+j.val)) := by
  decide +revert +kernel

private theorem marker {y : Row} (a : Lane .left y 6560 (-7520)) :
    ∃ k : Fin 11, ∃ q : Bool, Has y (-7550) 62 (tail k.val q) := by
  obtain ⟨k,hk,c⟩ := a.2.1.2
  have low : Has y (-7550) 30 861113758 := by
    have tab (j : Fin 30) : (861113758:Nat).testBit j.val=stock 0 (-30+j.val) := by
      decide +revert +kernel
    intro i hi
    rw [a.early _ (by omega),tab ⟨i,hi⟩,stock,stock]
    apply bit.same
    dsimp
    omega
  have b : Has y (-7520) 25 Form.left.word := fun i hi => (a.2.1.1 i hi).symm
  have d : Has y (-7495) 6 (Form.left.group.word k) := fun i hi => (c i hi).symm
  have e : Has y (-7489) 1 (y (-7489)).toNat := by
    intro i hi
    rw [show i=0 by omega]
    change _=y (-7489)
    cases y (-7489) <;> decide
  exact ⟨⟨k,hk⟩,_,low.append (b.append (d.append e))⟩

theorem west {x : Row} (a : Lane .left x 0 0) (t : Nat) (ht : t≤6590)
    (j : Int) (lo : -7550≤j) (hi : j≤ -7549) :
    frame x t j=(if t=6590 then false else stock t j) := by
  obtain ⟨l,c⟩ := a.left 160
  by_cases small : t<6560
  · rw [if_neg (by omega)]
    have h := c t (by omega) j (by omega)
    rwa [Nat.zero_add] at h
  obtain ⟨k,q,b⟩ := marker l
  let r := t-6560
  let i := (j+7550).toNat
  have m := b.after (m:=2) r (by unfold r;omega) i (by unfold i;omega)
  rw [table k q ⟨r,by unfold r;omega⟩ ⟨i,by unfold i;omega⟩] at m
  change (if r=30 then false else stock r (-30+i))=
    run (frame x 6560) r (-7550+r+i) at m
  rw [show t=6560+r by unfold r;omega,Ruler.add,frame,
    show j+↑r= -7550+↑r+↑i by unfold i;omega,←m]
  by_cases late : r=30
  · simp [late]
  rw [if_neg late,if_neg (by omega),stock,stock]
  apply bit.same
  unfold i
  omega

end Rule30.Two.Feedback.Five.Arrival
