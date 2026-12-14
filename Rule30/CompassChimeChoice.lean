import Rule30.CompassChimeTransfer

/-!
At a crest the joint gate writes a literal one. The following
crest two levels higher uses this one as the enable for its choice.
Changing it in between can force the short arm without changing the
later address at all.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Turn (top unit)
open Ruler (frame)

theorem crestPhase (j : Nat) : phase (top j)=2^j+2^(j+3)*(2*j) := by
  have u : top j=Tally.point j 0 := by simp [top,Tally.point]
  rw [u,block,total,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_one,
    Nat.pow_add,Nat.mul_assoc]
  rw [show 2^3*(2*j)=16*j by omega,Nat.add_zero]

theorem crestPath (j : Nat) :
    2^j ∣ Turn.step (top j) ∧ top (j+2)=Turn.step (top j)+2^j-1 ∧
      Turn.Hit (Turn.step (top j)) (top (j+2)) := by
  have p := Nat.two_pow_pos j
  refine ⟨?_,?_,?_⟩
  · rw [(Turn.crest j).2.2.1,Nat.mul_comm];exact Nat.dvd_mul_right ..
  · rw [(Turn.crest j).2.2.1,top,Nat.pow_add];omega
  obtain ⟨m,e⟩ := Turn.cycle j
  cases m with
  | zero => rw [iterateSource,top,top,Nat.pow_add] at e;omega
  | succ m => exact ⟨m,e⟩

namespace Panel
variable (q : Panel)

theorem driven (j : Nat) :
    let x := q.row (top j)
    q.latch x j=true ∧ frame x (q.start j false) (q.tag j)=false ∧
      frame x (q.finish j false) (q.tag j)=true ∧
      q.finish j false<q.P*fast j ∧ q.P*fast j<q.ticks (top j) := by
  have p := (Turn.crest j).1
  have w := q.enabled p
  rw [(Turn.crest j).2.1,long,Bool.and_eq_true] at w
  have v : frame (q.row (top j)) (q.start j false) (q.tag j)=false := by
    rw [row,start,q.offset,crestPhase,
      show 2^j+2^(j+3)*(2*j)+date j false (q.offsets j).1=
        base j+unit j*(q.offsets j).1+2^(j+3)*(2*j) by
          rw [base,date,shift,if_neg (by decide),Nat.add_zero,Nat.mul_add];omega,
      Turn.Panel.tag,q.stride,decide_eq_false (by omega : 2*j%2≠1),Bool.xor_false]
    exact Turn.reference (q.anti j)
  have g := w.2
  rw [reject,v,Bool.false_xor] at g
  have a : fast j<slow j := by have := order j;omega
  dsimp only
  rw [ticks,duration,←p,(Turn.crest j).2.1,span,if_pos rfl]
  exact ⟨w.1,v,g,(q.window j false).2.2,Nat.mul_lt_mul_of_pos_left a (q.e.positive _)⟩

theorem forced {k : Nat} {x : Row}
    (e : Rightmost x (q.row (top k)) (q.tap (k+1))) :
    let y := q.row (top k)
    q.latch y k=true ∧ q.latch x k=false ∧
      q.long y k=true ∧ q.long x k=false ∧
      HeadContact.Stops x q.source (q.distance k) ∧
      (∀ t, q.event y t=decide (t=q.P*slow k)) ∧
      (∀ t, q.event x t=decide (t=q.P*fast k)) := by
  have p := (Turn.crest k).1
  have a := q.sameStop p e (q.decreasing (show k<k+1 by omega))
  have z := (q.driven k).1
  have f : q.latch x k=false := by
    rw [latch,Bool.eq_not_of_ne (Ruler.front e _).1]
    change (!q.latch (q.row (top k)) k)=false
    rw [z];rfl
  have u : q.long x k=false := by rw [long,f];rfl
  have v := (q.enabled p).trans (Turn.crest k).2.1
  refine ⟨z,f,v,u,a,?_,?_⟩
  · intro t;rw [q.exactEvent (q.stop p),deadline,v];rfl
  intro t;rw [q.exactEvent a,deadline,u];rfl

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
