import Rule30.CompassSweepEdit

/-!
The later command really consumes the stored output. Reversing
only that cell preserves all intervening returns and the first
operand of the later gate. It reverses the second operand and
the one-cell decision, thereby excluding the original return.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state)
open Ruler (frame)
variable (q : Panel)

theorem same {n k m : Nat} (h : crest n k) (w : wait (step n) k m) {r : Nat} (p : r≤m) :
    ∀ t, q.returns (q.edited n) r t ↔ t=q.elapsed (step n) r := by
  apply q.timed
  intro i hi t
  have a := q.intact (w.2.1 i (by omega)) (q.tracks h i) t
  rw [event,a]
  exact q.alarm _ _

theorem consumed {n k m : Nat} (h : crest n k) (w : wait (step n) k m) :
    let b := label (step n) m
    let x := q.atStage b k
    let y := frame (q.edited n) (q.elapsed (step n) m+q.offset b k)
    q.value n=true ∧ q.peer x k=q.value n ∧ q.peer y k=(!q.value n) ∧
      q.latch x k=false ∧ q.latch y k=q.latch x k ∧
      q.test x k=false ∧ q.test y k=true ∧
      (state (step b)).record k=false ∧
      (state (step b)).record (k+1)=q.value n := by
  let b := label (step n) m
  have g := operands (w.1 m (Nat.le_refl _))
  have v : q.value n=true := by
    rw [(q.marked n).2.2.2.1,h.2]
    exact (operands (fall h).2.2).1
  have d : target b=k := w.2.2
  have p : k ∈ path b := (addresses ..).mpr ⟨Nat.le_of_eq d.symm,(w.1 m (Nat.le_refl _)).2.2⟩
  obtain ⟨_,_,_,a,c,_⟩ := q.tested p
  obtain ⟨u,h₁,e,_,_,f⟩ := q.visit p
  have l : q.latch (q.atStage b k) k=false := by
    rw [e,q.tentative h₁,f k (by omega),g.2.1];rfl
  have z := Ruler.front (q.tracks h m) (q.offset b k)
  change Rightmost _ (q.atStage b k) (q.tap (k+2)) at z
  rw [←Ruler.add] at z
  have y := Bool.eq_not_of_ne (Ruler.front z (q.sample k 1)).1
  have t := Bool.eq_not_of_ne (Ruler.front z (q.sample k 0)).1
  dsimp only at a c ⊢
  rw [d,decide_eq_false (by omega)] at a
  refine ⟨v,c.trans (g.1.trans v.symm),?_,l,Chime.Panel.common z
    (q.decreasing (by omega : k+1<k+2)) _,a,?_,?_,?_⟩
  · exact y.trans (congrArg Bool.not (c.trans (g.1.trans v.symm)))
  · exact t.trans (congrArg Bool.not a)
  · rw [change,w.2.2,g.2.1];simp
  rw [change,w.2.2,g.1,v];simp

theorem delayed {n k m : Nat} (h : crest n k) (w : wait (step n) k m) {t : Nat}
    (p : t≤q.elapsed (step n) (m+1)+q.last k) :
    ¬q.returns (q.edited n) (m+1) t := by
  rw [returns]
  rintro ⟨u,v,a,b,c⟩
  have e := (q.same h w (Nat.le_refl _) _).mp a
  rw [q.more] at p
  rw [e,event] at b
  have z := q.tracks h m
  rw [←w.2.2] at z
  rw [q.forced z (by rw [w.2.2];omega)] at b
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
