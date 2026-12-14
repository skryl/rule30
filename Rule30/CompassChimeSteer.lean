import Rule30.CompassChimeChoice

/-!
Both runs use the same local event predicate without a supplied
sequence of dates. A changed gate output preserves every intervening
date and later directs the other arm at the very same address.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Turn (top)
open Gray (index)
open Ruler (frame)

variable (q : Panel)

def switched (j : Nat) :=
  let n := top j
  let t := q.finish j false
  frame (Turn.flip (frame (q.row n) t) (q.tag j)) (q.ticks n-t)

theorem switchedStart (j : Nat) :
    Rightmost (q.switched j) (q.row (Turn.step (top j))) (q.tag j) := by
  have a := (q.driven j).2.2.2
  have u := Turn.contrast (frame (q.row (top j)) (q.finish j false)) (q.tag j)
    (q.ticks (top j)-q.finish j false)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega),q.transition] at u
  exact u

theorem track (j m : Nat) :
    let n := Turn.step (top j)
    Rightmost (frame (q.switched j) (q.elapsed n m)) (q.row (label n m)) (q.tag j) := by
  have u := Ruler.front (q.switchedStart j) (q.elapsed (Turn.step (top j)) m)
  rw [(q.reaches _ _).2.2] at u
  exact u

theorem safe {j m : Nat} (h : label (Turn.step (top j)) m≤top (j+2)) :
    let n := Turn.step (top j)
    ∀ t, q.returns (q.switched j) m t ↔ t=q.elapsed n m := by
  let n := Turn.step (top j)
  have p := crestPath j
  apply q.timed
  intro i hi t
  have a : n≤label n i := Nat.le_trans (Nat.le_add_right _ _) (Turn.increase _ _)
  have b : label n i<top (j+2) := Nat.lt_of_lt_of_le (higher n hi) h
  rw [p.2.1] at b
  have v := shallow p.1 a b
  let k := index (label n i)
  let x := frame (q.switched j) (q.elapsed n i)
  have e : Rightmost x (q.row (label n i)) (q.tag j) := q.track j i
  have r : q.tag j<q.tap k := q.decreasing (by unfold k;omega)
  have u : q.tag j<q.tap (k+1) := q.decreasing (by unfold k;omega)
  have g : q.tag j<q.tag k := q.decreasing (by unfold k;omega : k+3<j+3)
  have c : q.long x k=q.long (q.row (label n i)) k := by
    rw [long,long,latch,latch,common e u,reject,reject,common e g,common e g]
  have s := q.sameStop (show k=index (label n i) from rfl) e r
  change q.event x t=decide (t=q.ticks (label n i))
  rw [q.exactEvent s,←q.normal (show k=index (label n i) from rfl),deadline,deadline,c]

theorem branch {j m : Nat} (h : label (Turn.step (top j)) m=top (j+2)) :
    let n := Turn.step (top j)
    let s := q.elapsed n m
    let k := j+2
    let x := frame (q.row n) s
    let y := frame (q.switched j) s
    (∀ i≤m, ∀ t, q.returns (q.switched j) i t ↔ q.returns (q.row n) i t) ∧
      q.latch x k=true ∧ q.latch y k=false ∧ q.long x k=true ∧ q.long y k=false ∧
      HeadContact.Stops x q.source (q.distance k) ∧
      HeadContact.Stops y q.source (q.distance k) ∧
      (∀ t, q.returns (q.row n) (m+1) t ↔ t=s+q.P*slow k) ∧
      (∀ t, q.returns (q.switched j) (m+1) t ↔ t=s+q.P*fast k) := by
  let n := Turn.step (top j)
  have e := q.track j m
  dsimp only at e ⊢
  rw [h] at e
  obtain ⟨a,b,c,d,f,g,z⟩ := q.forced (k:=j+2) e
  rw [(q.reaches _ _).2.2,h]
  refine ⟨?_,a,b,c,d,q.stop (Turn.crest _).1,f,?_,q.extend (q.safe (Nat.le_of_eq h)) z⟩
  · intro i lo t
    have w : label n i≤top (j+2) := by
      by_cases w : i=m
      · rw [w];exact Nat.le_of_eq h
      exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (higher n (by omega : i<m)) h)
    rw [q.exactReturns]
    exact q.safe w t
  apply q.extend (q.exactReturns _ m)
  intro t
  rw [(q.reaches _ _).2.2,h,g]

theorem feedback (n limit : Nat) :
    ∃ j r m, limit<j ∧ limit<m ∧ limit<q.elapsed n r ∧ label n r=top j ∧
      let u := Turn.step (top j)
      let s := q.elapsed u m
      label u m=top (j+2) ∧
      (∀ i≤m, ∀ t, q.returns (q.switched j) i t ↔ q.returns (q.row u) i t) ∧
      (∀ t, q.returns (q.row u) (m+1) t ↔ t=s+q.P*slow (j+2)) ∧
      (∀ t, q.returns (q.switched j) (m+1) t ↔ t=s+q.P*fast (j+2)) := by
  obtain ⟨j,h,⟨r,p⟩,_⟩ := Turn.both n (n+2*limit+1)
  obtain ⟨v,b,⟨m,u⟩⟩ := crestPath j
  have e : label (Turn.step (top j)) m=top (j+2) := u
  have a : label n r=top j := p
  have g := depthBound v (e.trans b)
  obtain ⟨c,_,_,_,_,_,_,y,z⟩ := q.branch e
  refine ⟨j,r,m,by omega,by omega,?_,a,e,c,y,z⟩
  rw [elapsed,a]
  have k : j<2^j := Nat.lt_two_pow_self
  have s := monotone (show n≤top j by unfold top;omega)
  have f := Nat.le_mul_of_pos_left (phase (top j)-phase n) (q.e.positive q.i)
  change _≤q.P*(phase (top j)-phase n) at f
  have t : n+limit<top j := by unfold top;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
