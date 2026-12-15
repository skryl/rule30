import Rule30.TwoReachMarkerSupport

/-!
Decode the current pair-boundary configuration through the selected
exit. The finite scan reads pending unary marks, the current packet
and nothing about the earlier orbit. Its width is a bound on the
remaining operand lengths. On the dense layout the date argument
can always be zero.
-/
namespace Rule30.Two.Reach.Marker
open Feedback.Five (State packet)
open Ray (Label)

def probe (a : Bool) (n : Nat) (z : Row) (k : Nat) :=
  run z (time a (index n+k)-time a (index n))
    (site a (index n+k)-site a (index n)-1)

theorem probe_eq (a v : Bool) (x y n k : Nat) :
    probe a n (sample a v x y n) k=stream x y (index n+k) := by
  have e : time a (index n)≤time a (index n+k) := by
    unfold time
    apply Nat.mul_le_mul_left
    cases a
    · exact Nat.le_add_right _ _
    exact Feedback.Five.Serial.monotone (Nat.le_add_right _ _)
  have h : sample a v x y n=
      fun j => run (board a v x y) (time a (index n)) (j-(-site a (index n))) := by
    funext j
    unfold sample
    congr 1;omega
  rw [probe,h,Recurrent.translate,←run_add,Nat.add_sub_of_le e,
    show site a (index n+k)-site a (index n)-1-(-site a (index n))=
      site a (index n+k)-1 by omega]
  exact Bool.eq_iff_iff.mpr ((launch a v x y _).trans (high x y _).symm)

theorem uniform (n : Nat) (z : Row) :
    probe false n z=fun k => run z (39*k) (-18*(k:Int)-1) := by
  funext k
  unfold probe time site
  simp only [position,Bool.false_eq_true,if_false]
  congr 1 <;> omega

def scan (f : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | w+1 => if f w then some w else scan f w

def mark (x n : Nat) := if n≤x then some (x-n) else none

theorem found (f : Nat → Bool) (n x w : Nat) (h : x<n+w)
    (b : ∀ j, f j=true ↔ n+j=x) : scan f w=mark x n := by
  induction w with
  | zero => rw [scan,mark,if_neg (by omega)]
  | succ w ih =>
    simp only [scan,b]
    split
    · rw [mark,if_pos (by omega),show x-n=w by omega]
    exact ih (by omega)

def firstMark (a : Bool) (n w : Nat) (z : Row) :=
  scan (fun j => probe a n z (5*j)) w

def secondMark (a : Bool) (n w : Nat) (z : Row) :=
  scan (fun j => probe a n z (5*j+1)) w

theorem residual (a v : Bool) (x y n w : Nat) (h : max x y<n+w) :
    let z := sample a v x y n
    firstMark a n w z=mark x n ∧ secondMark a n w z=mark y n := by
  dsimp only [firstMark,secondMark]
  constructor <;> apply found _ _ _ _ (by omega) <;> intro j <;>
    rw [probe_eq,high,index,duration] <;> omega

def addressPC (z : Row) (a b : Bool) : Label 11 :=
  if z 7 then if z 4 then 8 else 9
  else if z 2 then 3 else if a then if b then 0 else 6 else 7

theorem current (a v : Bool) (x y n : Nat) :
    addressPC (sample a v x y n) (decide (n≤x)) (decide (n≤y))=Source.pc v x y n := by
  obtain ⟨q,b⟩ := answer a v x y n
  by_cases h : limit v x y<n
  · have k : ¬n≤min x y := by cases v <;> simp [limit] at h ⊢ <;> omega
    rw [addressPC,if_pos (q.trans (decide_eq_true h)),b (q.trans (decide_eq_true h)),
      Source.pc,if_neg k,if_pos h]
  rw [addressPC,if_neg (by rw [q,ready];simp [h]),Source.pc,
    show (2:Int)=↑(2:Nat) by rfl,bit _ _ _ _ _ _ (by decide),level,if_neg h]
  simp only [if_neg h]
  cases v <;> simp [limit] at h
  · rw [if_pos (show n≤min x y by omega)]
    simp only [Bool.false_and,Bool.false_eq_true,if_false,
      show (packet 2).testBit 2=false by rfl,
      decide_eq_true (show n≤x by omega),decide_eq_true (show n≤y by omega),if_true]
    rfl
  simp only [Bool.true_and,decide_eq_true_eq]
  split
  · rfl
  simp only [show (packet 2).testBit 2=false by rfl,Bool.false_eq_true,if_false]
  split <;> split <;> try split
  all_goals first | rfl | omega

def decode (a : Bool) (n w : Nat) (z : Row) : Ray.State 11 :=
  let x := firstMark a n w z
  let y := secondMark a n w z
  ⟨addressPC z x.isSome y.isSome,x.getD 0,y.getD 0⟩

theorem exact_state (a v : Bool) (x y n w : Nat) (h : max x y<n+w)
    (p : n≤limit v x y+1) :
    decode a n w (sample a v x y n)=Source.runPairs (Source.start v x y) n := by
  obtain ⟨l,r⟩ := residual a v x y n w h
  have m (u : Nat) : (mark u n).isSome=decide (n≤u) ∧ (mark u n).getD 0=u-n := by
    unfold mark
    split <;> simp_all <;> omega
  simp only [decode,l,r,(m x).1,(m x).2,(m y).1,(m y).2,current,Source.exact_state,
    Source.expected,Nat.min_eq_left p]

theorem dense (v : Bool) (x y n w : Nat) (h : max x y<n+w)
    (p : n≤limit v x y+1) :
    decode false 0 w (sample false v x y n)=Source.runPairs (Source.start v x y) n := by
  rw [←exact_state false v x y n w h p]
  simp only [decode,firstMark,secondMark,uniform]

end Rule30.Two.Reach.Marker
