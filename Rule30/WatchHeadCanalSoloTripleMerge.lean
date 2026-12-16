import Rule30.WatchHeadCanalSoloEdgeResult

/-! Two pairs of right extensions lose their distinction after
one or two ticks. In the meantime all observations strictly west of
the input already coincide. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)

def Same (x y : Row) (j : Int) := ∀i<j,x i=y i
def Hidden (x y : Row) (j : Int) := ∀t,Same (run x t) (run y t) j

def wave (x : Row) (j p : Int) : Row :=
  fun i => if i<j then x i else decide ((i-j)%3=p)
def mark (x : Row) (j : Int) : Row :=
  fun i => if i<j then x i else decide (i=j)
def late (x : Row) (j : Int) (b : Bool) :=
  if b then wave (mark x j) (j+1) 0 else mark x j

variable {x y : Row} {j p : Int}

theorem untouched (x : Row) (j p : Int) : Same (wave x j p) x j := fun _ h => if_pos h

theorem stripe (hp : p=0 ∨ p=1) (i : Int) (hi : j<i) :
    Rule30.step (wave x j p) i=true := by
  simp only [Rule30.step,localRule,wave,if_neg (by omega : ¬i-1<j),
    if_neg (by omega : ¬i<j),if_neg (by omega : ¬i+1<j)]
  rcases (by omega : (i-j)%3=p ∨ (i-1-j)%3=p ∨ (i+1-j)%3=p) with h|h|h
  · rw [decide_eq_true h,decide_eq_false (by omega : (i-1-j)%3≠p)];simp
  · rw [decide_eq_true h,decide_eq_false (by omega : (i-j)%3≠p),
      decide_eq_false (by omega : (i+1-j)%3≠p)];rfl
  rw [decide_eq_true h,decide_eq_false (by omega : (i-1-j)%3≠p)];simp

theorem fusion (h : x (j-1)=true) : Rule30.step (wave x j 0)=Rule30.step (wave x j 1) := by
  funext i
  rcases (show i<j-1 ∨ i=j-1 ∨ i=j ∨ j<i by omega) with l|rfl|rfl|l
  · simp only [Rule30.step,wave,if_pos (by omega : i-1<j),if_pos (by omega : i<j),
      if_pos (by omega : i+1<j)]
  · simp only [Rule30.step,localRule,wave,if_pos (by omega : j-1-1<j),
      if_pos (by omega : j-1<j),h,Bool.true_or]
  · simp [Rule30.step,localRule,wave,show i-1<i by omega,show ¬i+1<i by omega,
      show i+1-i=1 by omega]
  rw [stripe (.inl rfl) i l,stripe (.inr rfl) i l]

theorem shield (h : x (j-1)=true) : Hidden (wave x j 0) (wave x j 1) j := by
  intro t
  cases t with
  | zero => intro i hi;simp [run,wave,hi]
  | succ t =>
    rw [show t+1=1+t by omega,run_add,run_add,
      show run (wave x j 0) 1=run (wave x j 1) 1 from fusion h]
    intro i _;rfl

theorem lateOld (x : Row) (j : Int) (b : Bool) (i : Int) (l : i≤j) :
    late x j b i=mark x j i := by cases b <;> simp [late,wave,show i<j+1 by omega]

theorem lateWest (x : Row) (j : Int) (b : Bool) (i : Int) (l : i<j) :
    Rule30.step (late x j b) i=Rule30.step (mark x j) i := by
  rw [Rule30.step,lateOld _ _ _ _ (by omega),lateOld _ _ _ _ (by omega),
    lateOld _ _ _ _ (by omega)];rfl

theorem center (x : Row) (j : Int) (b : Bool) :
    Rule30.step (late x j b) j=(!x (j-1)) := by
  rw [Rule30.step,lateOld _ _ _ _ (by omega),lateOld _ _ _ _ (by omega)]
  simp [mark,localRule,show j-1<j by omega]

theorem nextBit (x : Row) (j : Int) (b : Bool) :
    Rule30.step (late x j b) (j+1)=(!b) := by
  cases b <;> simp [late,mark,Rule30.step,localRule,wave,show ¬j+1<j by omega,
    show ¬j+1+1<j by omega,show ¬j+1+1=j by omega] <;> omega

theorem far (x : Row) (j : Int) (b : Bool) (i : Int) (l : j+1<i) :
    Rule30.step (late x j b) i=b := by
  cases b
  · simp [late,Rule30.step,localRule,mark,show ¬i-1<j by omega,show ¬i<j by omega,
      show ¬i+1<j by omega,show i-1≠j by omega,show i≠j by omega,show i+1≠j by omega]
  exact stripe (.inl rfl) _ l

theorem erase (h : x (j-1)=false) : run (late x j false) 2=run (late x j true) 2 := by
  funext i
  change Rule30.step (Rule30.step (late x j false)) i=Rule30.step (Rule30.step (late x j true)) i
  have mid (b : Bool) : Rule30.step (late x j b) j=true := by rw [center,h];rfl
  have prior (b : Bool) (k : Int) (l : k≤j) :
      Rule30.step (late x j b) k=Rule30.step (late x j false) k := by
    rcases (show k<j ∨ k=j by omega) with g|rfl
    · rw [lateWest _ _ _ _ g,lateWest _ _ _ _ g]
    rw [mid,mid]
  conv => lhs;rw [Rule30.step]
  conv => rhs;rw [Rule30.step]
  rcases (by omega : i<j ∨ i=j ∨ i=j+1 ∨ i=j+2 ∨ j+2<i) with l|l|l|l|l
  · rw [prior true _ (by omega),prior true _ (by omega),prior true _ (by omega)]
  · rw [l,mid,mid,prior true _ (by omega),localRule,localRule,Bool.true_or,Bool.true_or]
  · rw [l,show j+1-1=j by omega,mid,mid,nextBit,nextBit,far _ _ _ _ (by omega),
      far _ _ _ _ (by omega)];rfl
  · rw [l,show j+2-1=j+1 by omega,nextBit,nextBit]
    simp only [far x j _ (j+2) (by omega),far x j _ (j+2+1) (by omega)];rfl
  simp only [far x j _ (i-1) (by omega),far x j _ i (by omega),far x j _ (i+1) (by omega)];rfl

theorem vanishes (h : x (j-1)=false) : Hidden (late x j false) (late x j true) j := by
  intro t i l
  match t with
  | 0 => exact (lateOld x j false i (by omega)).trans (lateOld x j true i (by omega)).symm
  | 1 => exact (lateWest x j false i l).trans (lateWest x j true i l).symm
  | t+2 =>
    rw [show t+2=2+t by omega,run_add,run_add,erase h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
