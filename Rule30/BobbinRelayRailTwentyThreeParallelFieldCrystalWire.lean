import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalHigh

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common launch and common recurrent plate retain both a natural
number and the extra-pulse bit. The pin is high until the last
group and then gives the complement of the bit.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
variable {b : Bool}

theorem launch (hn : 2≤n) (h : source x n i b) (d : drop x n=load s) :
    live (steps x 444) (n+717) i b ∧ drop (steps x 444) (n+717)=s := by
  apply forward hn h d
  cases b
  · exact low _
  · exact high _

theorem liveMode :
    live x n i b ↔ mode x n (i+(!b).toNat) (if b then 47 else 0) := by
  cases b with
  | true => rfl
  | false =>
    rw [live,mode,←film_more]
    rfl

theorem send (hn : 2≤n) (h : live x n i b) (d : drop x n=wire s) :
    live (steps x 54) (n+82) i b ∧ drop (steps x 54) (n+82)=s := by
  rw [liveMode] at h ⊢
  exact next hn h d (by cases b <;> simp [admitted])

theorem delay (h : live x n (i+k) b) : live (steps x (48*i)) n k b := by
  rw [live,←film_more] at h
  have a := (Live.split h).2
  rw [train_len,show pulse48.reverse.length=48 by rfl,List.length_nil,Nat.add_zero] at a
  exact a

theorem read (hn : 2≤n) (h : live x n i b) :
    steps x 95 (n-1)=(!b || decide (0<i)) := by
  have raw (p : Trace) (q : Carry) (g : Future x n p) (e : p[95]?=some q) :
      steps x 95 (n-1)=q.bit :=
    Field.extract (show Field.Mark x (n-1+1) p from by
      rw [Nat.sub_add_cancel (by omega)];exact ⟨g⟩) 95 e
  cases i with
  | zero =>
    cases b
    · exact raw _ hot h rfl
    · exact raw _ warm h rfl
  | succ i =>
    rw [live,show i+1=1+i by omega,←film_more] at h
    rw [decide_eq_true (by omega : 0<i+1),Bool.or_true]
    apply raw _ hot h
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      rw [show i+1=1+i by omega,←film_more]
      rfl

theorem report (hn : 2≤n) (h : live x n i b) (l : k≤i) :
    steps x (48*k+95) (n-1)=(!b || decide (k<i)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [steps_add,read hn (delay h),show k<k+j ↔ 0<j by omega]

theorem endpoint (hn : 2≤n) (h : live x n i b) :
    steps x (48*i+(96-b.toNat)) (n-1)=false := by
  rw [show i=i+0 by omega] at h
  have a := delay h
  rw [steps_add]
  have f : Field.Mark (steps x (48*i)) (n-1+1) (front b) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact ⟨a⟩
  have e : (front b)[96-b.toNat]?=some warm := by cases b <;> rfl
  exact Field.extract f _ e

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
