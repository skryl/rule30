import Rule30.CompassSweepProtect

/-!
A one-cell comparison after the final stage has made its decision.
The bit being changed is the uncorrected literal logical output at
29 blocks. The ordinary orbit has no such change.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state)
open Ruler (frame)
variable (q : Panel)

def mark (n : Nat) := q.offset n (target n)+29*q.pulse (target n)
def value (n : Nat) := frame (q.row n) (q.mark n) (q.tap (target n+1))
def altered (n : Nat) := Turn.flip (frame (q.row n) (q.mark n)) (q.tap (target n+1))
def edited (n : Nat) := frame (q.altered n) (q.time n-q.mark n)

theorem atEnd (j : Nat) : q.sample j 1<29*q.pulse j ∧ 29*q.pulse j<q.last j := by
  refine ⟨?_,(q.onTime j).2.2.1⟩
  rw [sample,Chime.Panel.pulse,Nat.mul_left_comm 29]
  apply Nat.mul_lt_mul_of_pos_left _ (q.e.positive q.i)
  have p := Nat.two_pow_pos j
  unfold shift
  cases q.lane j 1 <;> simp [Nat.pow_succ] <;> omega

theorem marked (n : Nat) :
    let k := target n
    q.offset n k+q.sample k 1<q.mark n ∧ q.mark n<q.time n ∧
      q.value n=(q.result (q.atStage n k) k ^^ q.bias k) ∧
      q.value n=(state (step n)).record k ∧
      q.altered n (q.tap (k+1))=(!q.value n) ∧
      ∀ i, i≠q.tap (k+1) → q.altered n i=frame (q.row n) (q.mark n) i := by
  have v : target n ∈ path n := (addresses ..).mpr ⟨Nat.le_refl _,(valid n).1⟩
  obtain ⟨m,h,u,_,_,_⟩ := q.visit v
  obtain ⟨a,_,_,e,_⟩ := q.written n
  have b := q.atEnd (target n)
  have y : q.value n=(q.result (q.atStage n (target n)) (target n) ^^ q.bias (target n)) := by
    rw [value,mark,Ruler.add]
    change frame (q.atStage n (target n)) _ _=_
    rw [u,q.late,(q.physical h).2.2.2]
  exact ⟨Nat.add_lt_add_left b.1 _,by unfold mark;omega,y,y.trans e,Turn.isolated _ _⟩

theorem differs (n : Nat) :
    Rightmost (q.edited n) (q.row (step n)) (q.tap (target n+1)) := by
  have u := Turn.contrast (frame (q.row n) (q.mark n)) (q.tap (target n+1))
    (q.time n-q.mark n)
  rw [←Ruler.add,Nat.add_sub_of_le (Nat.le_of_lt (q.marked n).2.1),q.done] at u
  exact u

theorem tracks {n k : Nat} (h : crest n k) (i : Nat) :
    Rightmost (frame (q.edited n) (q.elapsed (step n) i)) (q.row (label (step n) i))
      (q.tap (k+2)) := by
  have u := Ruler.front (q.differs n) (q.elapsed (step n) i)
  rw [(q.reaches _ _).2.2,h.2] at u
  exact u

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
