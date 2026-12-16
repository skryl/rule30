import Rule30.CompassGrowthCounterRacePairTagShiftSource

/-!
A closed form for the ordinary command heads. The even item
of each unshifted pair is high. After the extra zero all even
commands are low and all odd commands are high.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def aligned (i : Nat) := decide (i%2=0)
def phase (i : Nat) : Fin 4 := ⟨i%4,by omega⟩

variable {w u : Tape} {a i j m n k : Nat} {c : Config}

private theorem pre (e : w++[true,false]=true::false::u) (l : i<4) :
    (after (cfg 0 (true::false::w)) i).tape.head?=some (aligned i) := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · change (w++[true,false]).head?=some true
    rw [e];rfl
  change (after (cfg 2 (w++[true,false])) 1).tape.head?=some false
  rw [e];rfl

private theorem post (h : 0<a) (l : i<4) :
    (after (cfg 0 (turn a)) i).tape.head?=some (!aligned i) := by
  cases a with
  | zero => omega
  | succ a =>
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · rw [(loop a).1];rfl
    rw [next _ 2,(loop a).1];rfl

theorem finite_head (l : i<8*block n) :
    (source (finite n) i).tape.head?=some (aligned i) := by
  let j := i/4
  let d := i%4
  have e : i=4*j+d := by unfold j d;omega
  have g : j<2*block n := by unfold j;omega
  have f : aligned i=aligned d := by unfold aligned d;congr 2;omega
  rw [f,e,source,plus]
  change (after (after (cfg 0 (full (2*block n))) (4*j)) _).tape.head?=_
  rw [remain (by omega),show 2*block n-j=2*block n-j-1+1 by omega]
  apply pre (w:=full (2*block n-j-1)) (u:=full (2*block n-j-1))
  · rw [append];rfl
  unfold d;omega

theorem extra_head (n k i : Nat) :
    (source (extra n k) i).tape.head?=
      some (if i<4*block k then aligned i else !aligned i) := by
  let j := i/4
  let d := i%4
  have e : i=4*j+d := by unfold j d;omega
  have f : aligned i=aligned d := by unfold aligned d;congr 2;omega
  by_cases l : i<4*block k
  · have g : j<block k := by unfold j;omega
    rw [if_pos l,f,e,source,plus]
    change (after (after (cfg 0 (pairs (2*block k) (turn (2*(block n-block k))))) (4*j)) _).tape.head?=_
    rw [moved (by omega),show 2*(block k-j)=2*(block k-j-1)+2 by omega]
    let v := pairs (2*(block k-j-1)) (turn (2*(block n-block k)+j))
    exact pre (w:=true::false::v) (u:=v++[true,false]) rfl (by unfold d;omega)
  have g : i=4*block k+(4*(j-block k)+d) := by unfold j d;omega
  have h : 0<2*(block n-block k)+block k := by unfold block;omega
  have a := arrive n k
  rw [source] at a
  rw [if_neg l,f,g,source,plus,a,plus,shifted h]
  exact post h (by unfold d;omega)

theorem rotation (h : ∀j<i,(source w j).tape.head?≠none) :
    (source w i).phase=phase i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := ih (fun j l => h j (by omega))
    have p : (source w i).tape≠[] := by
      intro e
      have f := h i (by omega)
      rw [e] at f;contradiction
    have e : source w (i+1)=CTS.next (source w i) := next _ _
    rw [e,CTS.next]
    split
    · contradiction
    apply Fin.ext
    change ((source w i).phase.val+1)%4=(i+1)%4
    rw [g]
    change (i%4+1)%4=(i+1)%4
    omega

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
