import Rule30.CompassSweepFeedback

/-!
Both operands are visible before the decision. The first is held
complemented on the latch. The second is literal on the test ray
six blocks before the one-cell gate. Flipping the previous write
changes only the second of these two readings.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state)
open Ruler (frame)
variable (q : Panel)

def readTime (j : Nat) := q.P*(2^j+2^(j+1)*q.shift j)
def read (x : Row) (j : Nat) := frame x (q.readTime j) (q.tap (j+2))

theorem early (j : Nat) :
    q.distance j/2<q.pulse j ∧ q.pulse j≤q.readTime j ∧ q.readTime j<q.sample j 0 ∧
      q.readTime j+6*q.pulse j=q.sample j 0 ∧ q.readTime j+8*q.pulse j=q.sample j 1 := by
  have k := Nat.two_pow_pos j
  have h := q.e.positive q.i
  have v : q.pulse j≤q.readTime j := Nat.mul_le_mul_left q.P (Nat.le_add_right _ _)
  refine ⟨q.promptly _,v,?_,?_,?_⟩
  · rw [readTime,sample,Nat.add_zero (q.shift j)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) h
  · rw [readTime,sample,Nat.add_zero (q.shift j),Chime.Panel.pulse,Nat.mul_left_comm 6,←Nat.mul_add]
    apply congrArg (fun x => q.P*x)
    omega
  rw [readTime,sample,Nat.mul_succ,Chime.Panel.pulse,Nat.mul_left_comm 8,←Nat.mul_add]
  apply congrArg (fun x => q.P*x)
  rw [Nat.pow_succ];omega

theorem earlier (n j : Nat) : q.read (q.row n) j=q.peer (q.row n) j := by
  have v : 8*q.pulse j=q.P*(2^(j+2)*2) := by
    rw [Chime.Panel.pulse,Nat.mul_left_comm,Nat.pow_add]
    apply congrArg (fun x => q.P*x)
    omega
  rw [read,peer,←(q.early j).2.2.2.2,v,readTime,Chime.Panel.row,←Nat.mul_add,
    Chime.Panel.offset,Chime.Panel.offset,←Nat.add_assoc (Chime.phase n) _ (2^(j+2)*2),q.stride]
  simp

theorem raw {n i : Nat} (v : i ∈ path n) :
    let x := q.atStage n i
    q.read x i=(state n).record (i+1) ∧
      q.latch x i=(!(state n).record i) ∧
      q.test x i=(!q.latch x i ^^ q.read x i) := by
  obtain ⟨m,h,u,_,_,a⟩ := q.visit v
  dsimp only
  rw [u,q.earlier,q.operand h,q.tentative h,(q.decision h).1,mismatch,
    a i (by omega),a (i+1) (by omega)]
  simp

theorem directed {n k m : Nat} (h : crest n k) (w : wait (step n) k m) :
    let b := label (step n) m
    let x := q.atStage b k
    let y := frame (q.edited n) (q.elapsed (step n) m+q.offset b k)
    q.read x k=q.value n ∧ q.read y k=(!q.value n) ∧
      q.latch x k=false ∧ q.latch y k=false ∧ q.test x k=false ∧ q.test y k=true := by
  have v := (addresses (label (step n) m) k).mpr
    ⟨Nat.le_of_eq w.2.2.symm,(w.1 _ (Nat.le_refl _)).2.2⟩
  have z := Ruler.front (q.tracks h m) (q.offset (label (step n) m) k)
  change Rightmost _ (q.atStage (label (step n) m) k) (q.tap (k+2)) at z
  rw [←Ruler.add] at z
  obtain ⟨a,_,_,b,c,d,e,_⟩ := q.consumed h w
  have u := (q.raw v).1.trans ((operands (w.1 _ (Nat.le_refl _))).1.trans a.symm)
  exact ⟨u,(Bool.eq_not_of_ne (Ruler.front z (q.readTime k)).1).trans
    (congrArg Bool.not u),b,c.trans b,d,e⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
