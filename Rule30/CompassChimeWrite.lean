import Rule30.CompassChimeDistance

/-!
Transport of the selected raw writes to the new clock. For either
arm the physical inputs, pulse, and output lie strictly inside its
command. The second arm uses the first output as its selector.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index state)
open Ruler (frame)
open Turn (branch)

theorem shortWait (j : Nat) : wait j≤4*2^j := by
  have s : (4+81*2^j)%4≤2 := by
    cases j with
    | zero => decide
    | succ j => rw [Nat.pow_succ];omega
  have f := Nat.mul_le_mul_left (Turn.unit j) s
  rw [wait]
  exact Nat.le_trans f (by rw [Turn.unit,Nat.pow_succ];omega)

namespace Panel
variable (q : Panel)

def load (x : Row) (j : Nat) := frame x (q.P*wait j)
def actionTime (j : Nat) := q.P*wait j+q.delayAt j
def result (x : Row) (j : Nat) := frame x (q.actionTime j) (q.receiver j)

theorem timely (j : Nat) :
    q.P*wait j<q.actionTime j ∧ q.actionTime j≤q.P*(6*2^j) := by
  have p := (Gray.Panel.timely q (Nat.le_of_eq (Turn.crest j).1)).1
  have u := (q.e.timely (q.i+(j+1))).2.1
  rw [HeadContact.Train.spacing,Nat.pow_add,←Nat.mul_assoc] at u
  change _≤q.P*2^(j+1) at u
  have v := q.range j
  have t := q.below j
  have e := (q.geometry 0).2.1
  rw [Tally.Board.first] at e
  have b := (q.geometry 0).1
  have l : q.delayAt j≤q.P*2^(j+1) := by
    apply Nat.le_trans _ u
    unfold Gray.Panel.delayAt Pulse.travel HeadContact.Train.duration
    unfold Gray.Panel.receiver Tally.Board.tap HeadContact.Train.ray at *
    unfold Tally.Board.source at e
    omega
  have k := Nat.mul_le_mul_left q.P (show wait j+2^(j+1)≤6*2^j by
    rw [Nat.pow_succ];have := shortWait j;omega)
  rw [Nat.mul_add] at k
  unfold actionTime
  omega

theorem holds {n j : Nat} (h : j=index n) :
    q.load (q.row n) j (q.receiver j)=q.raw n j ∧
      q.load (q.row n) j (q.selector j)=true ∧
      q.result (q.row n) j=q.write n j := by
  have g := q.sync h
  have u : q.tag j<q.receiver j := q.decreasing (show j+1<j+3 by omega)
  have v := (q.range j).1
  refine ⟨g _ u,(g _ (by omega)).trans (q.launch h).2.1,?_⟩
  rw [result,actionTime,Ruler.add]
  exact Ruler.same (a:=q.receiver j) (fun i hi => g i (by omega)) _ _ (Int.le_refl _)

theorem physical {n j : Nat} (h : j=index n) :
    let x := q.row n
    let y := q.load x j
    let z := q.result x j
    y (q.selector j)=true ∧ z=(!y (q.receiver j)) ∧
      (y (q.receiver j) ^^ q.bias j)=(state n).record j ∧
      (z ^^ q.bias j)=q.latch x j := by
  obtain ⟨a,b,c⟩ := q.holds h
  obtain ⟨_,_,e,f,g⟩ := q.launch h
  dsimp only
  rw [a,c,e,q.tentative h]
  exact ⟨b,rfl,f,by rw [←e,g]⟩

theorem writeFirst {n j : Nat} (h : j=index n) (b : branch n j=false) :
    let x := q.row n
    q.actionTime j<q.ticks n ∧
      (q.result x j ^^ q.bias j)=(state (Turn.step n)).record j := by
  have e : q.ticks n=q.P*fast j := by rw [ticks,duration,←h,b];rfl
  have u := (q.timely j).2
  have v := (q.window j false).1
  have w := (q.onTime j).2
  have p := (q.window j false).2.1
  dsimp only
  rw [e,(q.holds h).2.2]
  exact ⟨by omega,(q.short h b).2.2.2⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
