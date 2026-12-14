import Rule30.CompassChimeProtect

/-!
After the change, the high command encounters a new first stop
three levels earlier. The new return is earlier by a factor of
more than eight for either value of the new enable bit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index state)
open Turn (near top)
open Ruler (frame)
open HeadContact (Stops)

theorem separation (j : Nat) : 8*slow (j+1)<slow (j+4) := by
  have p := Nat.two_pow_pos j
  unfold slow
  rw [Nat.pow_add 2 j 4,Nat.pow_succ]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.mul_comm (2^j) 2,Nat.mul_comm (2^j) (2^4),←Nat.mul_assoc j 2,
    ←Nat.mul_assoc j (2^4)]
  simp only [←Nat.mul_assoc]
  rw [show 8*32*j*2=32*j*2^4 by omega]
  omega

theorem fromNear (j : Nat) :
    Turn.Hit (Turn.step (near j)) (top (j+4)) := by
  obtain ⟨k,e⟩ := (Turn.paths j).2
  cases k with
  | zero =>
    have p := Nat.two_pow_pos j
    rw [iterateSource,near,top,Nat.pow_add] at e
    omega
  | succ k => exact ⟨k,e⟩

namespace Panel
variable (q : Panel)

theorem marked (j : Nat) :
    let n := near j
    let z := q.row n
    q.latch z j=false ∧ frame z (29*q.pulse j) (q.tap (j+1))=false ∧
      frame z (29*q.pulse j) (q.tap (j+1))=(state (Turn.step n)).record j ∧
      q.finish j false≤29*q.pulse j ∧ 29*q.pulse j<q.ticks n := by
  have p := (Turn.close j).1
  have u := Turn.nearRetained j _ (Nat.le_refl _) (by
    have := Nat.two_pow_pos j
    rw [(Turn.close j).2.2.1,top,Nat.pow_add];omega)
  have v := u
  rw [Turn.change,(Turn.close j).2.2.2,decide_eq_true rfl,Bool.xor_true] at v
  have a : q.ticks (near j)=q.P*fast j := by
    rw [ticks,duration,←p,(Turn.close j).2.1];rfl
  dsimp only
  rw [q.late,q.tentative p,v,u,a]
  exact ⟨rfl,rfl,rfl,(q.onTime j).2.1,(q.onTime j).2.2.1⟩

theorem cutoff {j : Nat} {x : Row}
    (e : Rightmost x (q.row (top (j+4))) (q.tap (j+1))) :
    q.Contact (q.row (top (j+4))) (j+1) false ∧ q.Contact x (j+1) true := by
  have p := (Turn.crest (j+4)).1
  have a := q.early p
  have g := q.decreasing (show j+1<j+4+1 by omega)
  have h : j+1≤index (top (j+4)) := by omega
  have z : q.row (top (j+4)) (q.tap (j+1))=false :=
    (a _ g).trans (q.closeWrite j).2.1
  have w : x (q.tap (j+1))=true := by rw [Bool.eq_not_of_ne e.1,z];rfl
  have u := q.contact h x (fun i hi => (e.2 i hi).trans (a i (by omega)))
  have v := q.contact h (q.row (top (j+4))) (fun i hi => a i (by omega))
  rw [w] at u
  rw [z] at v
  exact ⟨v,u⟩

theorem earlier {j : Nat} {x : Row}
    (e : Rightmost x (q.row (top (j+4))) (q.tap (j+1))) :
    let d := q.deadline x (j+1)
    0<d ∧ 8*d<q.ticks (top (j+4)) ∧
      ∀ t, q.event x t=decide (t=d) := by
  have p := (Turn.crest (j+4)).1
  have s := (q.cutoff e).2.2.2.1.mpr rfl
  have v := q.limits x (j+1)
  have u := q.ready (j+1)
  have a := Nat.mul_lt_mul_of_pos_left (separation j) (q.e.positive q.i)
  change q.P*(8*slow (j+1))<q.P*slow (j+4) at a
  rw [Nat.mul_left_comm] at a
  dsimp only
  rw [ticks,duration,←p,(Turn.crest (j+4)).2.1,span,if_pos rfl]
  exact ⟨by omega,by omega,q.exactEvent s⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
