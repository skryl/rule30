import Rule30.ForwardLoomBendRelay

/-! One literal switch launches a zero pulse. Without it, the same
station starts with a one and both rounds still execute. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile Ruler

def idle (n : Nat) (i : Int) := ground 0 (i-inlet n)
def input (n : Nat) (b : Bool) : Row := if b then seed n false else idle n
def rest (n t : Nat) (i : Int) := ground t (i+↑(date n)-↑t)

theorem next (t : Nat) (i : Int) :
    ground (t+1) i=localRule (ground t i) (ground t (i+1)) (ground t (i+2)) := by
  by_cases l : i<0
  · exact forward _ _ l
  simp only [ground,if_neg l,if_neg (show ¬i< -7 by omega),if_neg (show ¬i+1<0 by omega),
    if_neg (show ¬i+2<0 by omega),if_neg (show ¬i+1< -7 by omega),if_neg (show ¬i+2< -7 by omega)]
  exact lane_next _ _

variable (n t : Nat)

theorem still (i : Int) : run (idle n) t i=rest n t i := by
  induction t generalizing i with
  | zero =>
    rw [run,idle,rest,show i+↑(date n)-↑(0:Nat)=i-inlet n by have := here n;omega]
  | succ t ih =>
    rw [run,step,ih,ih,ih,rest,rest,rest,rest,next t (i+↑(date n)-↑(t+1:Nat))]
    congr 2 <;> omega

theorem shifted (i : Int) (l : i≥inlet n) :
    idle n i=lane false 0 (i-sender n) := by
  rw [idle,ground,if_neg (by omega),if_neg (by omega),lane,lane,
    show (i-inlet n)%26=(i-sender n)%26 by unfold inlet Phase.lip;omega]

theorem single (i : Int) : input n false i≠input n true i ↔ i=sender n+11 := by
  change idle n i≠seed n false i ↔ _
  rw [seed]
  split
  · simp [idle];unfold inlet Phase.lip at *;omega
  rw [shifted _ _ (by omega),Phase.source]
  split
  · rw [lane,lane,show (i-(sender n-26))%26=(i-sender n)%26 by omega]
    simp;omega
  split
  · rename_i h
    have z := Phase.senderBits false ⟨(i-(sender n-26)).toNat,by omega⟩
    dsimp only at z
    rw [z,lane]
    by_cases e : i=sender n+11
    · rw [if_pos (by omega),show (i-sender n)%26=11 by omega]
      exact iff_of_true (by decide) e
    rw [if_neg (by omega),iff_false_intro e]
    simp [ne_eq]
    change (tile false).testBit _=_
    split
    · congr 1;omega
    congr 1;omega
  simp;omega

theorem reserve : Port (run (idle n) (date n)) true := by
  have w (i : Int) : run (idle n) (date n) i=ground 9 i := by
    rw [still,rest,show i+↑(date n)-↑(date n)=i by omega]
    simp only [ground,west,lane,clock,show date n%17=9%17 by unfold date Phase.transit;omega]
  refine ⟨?_,fun _ => ?_⟩
  · intro i hi
    rw [w]
    have e : ∀ j : Fin 28, ground 9 (-24+↑j.val)=(payload true).testBit j.val := by decide +kernel
    exact e ⟨i,hi⟩
  rw [w];decide +kernel

theorem arrive (b : Bool) : Port (run (input n b) (date n)) (!b) := by
  cases b
  · exact reserve n
  exact dock n false

end Rule30.ForwardLoom.Bend
