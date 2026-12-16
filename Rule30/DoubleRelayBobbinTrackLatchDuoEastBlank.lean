import Rule30.DoubleRelayBobbinTrackLatchDuoEastWord

/-! A family of retries with a prescribed quiet width on the western
side of a low head. The choice uses the command date with its two
low octal bits discarded. No knowledge of the head is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def wait : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, n => n%2 + 2 * wait w ((n+7*(n%2))/2)

theorem bound (w n : Nat) : wait w n < 2^w := by
  induction w generalizing n with
  | zero => simp [wait]
  | succ w ih =>
    rw [wait,Nat.pow_succ]
    have := ih ((n+7*(n%2))/2)
    omega

theorem cancels (w n : Nat) : 2^w ∣ n + 7*wait w n := by
  induction w generalizing n with
  | zero => simp
  | succ w ih =>
    obtain ⟨y,e⟩ := ih ((n+7*(n%2))/2)
    refine ⟨y,?_⟩
    rw [wait,Nat.pow_succ,Nat.mul_right_comm]
    omega

variable (P v : Word)

def amount (i : Nat) := opening P v i / 2^(3*i+2)
def retry (i w n : Nat) := wait w (amount P v i)+2^w*n
def instant (i w n : Nat) := date P v i (retry P v i w n)
def point (i w n : Nat) := site P v i (retry P v i w n)
def active (i : Nat) (b : Bool) := 2^(3*i+1)*b.toNat

theorem interval (i w n : Nat) :
    2^w*n ≤ retry P v i w n ∧ retry P v i w n < 2^w*(n+1) := by
  rw [retry,Nat.mul_succ]
  have := bound w (amount P v i)
  omega

theorem at_tick (i : Nat) :
    amount P v i=(tick P v i-1)/(4*stepSize P v i) := by
  have z : 0 < (gate P v).P := by
    have r := radius P v i
    apply Nat.pos_of_ne_zero;intro e
    have : (gate P v).P=0 := e
    simp [stepSize,this] at r
  rw [amount,clock,Nat.add_sub_cancel,Nat.pow_add 2 (3*i) 2,
    stepSize,Nat.mul_comm 4,Nat.mul_assoc,Nat.mul_div_mul_left _ _ z]

theorem tap_gap (i w : Nat) :
    (gate P v).tap (3*i+2+w) < (gate P v).tap (3*i+1) - ↑w := by
  induction w with
  | zero => simpa using (gate P v).decreasing (show 3*i+1<3*i+2 by omega)
  | succ w ih =>
    have := (gate P v).decreasing (show 3*i+2+w<3*i+2+(w+1) by omega)
    omega

variable {P v} {H : Prop}

theorem portion (h : Emitter P v H) (i : Nat) :
    amount P v i=2+2*Queue.body (expanded P v i).tail ∧
    opening P v i=active i (samples P v true i)+2^(3*i+2)*amount P v i := by
  rw [amount,stamp h i,actual h]
  change _ ∧ _=active i ((expanded P v i).headD false)+_
  cases e : expanded P v i with
  | nil => exact False.elim (live h i e)
  | cons b w =>
    rw [Queue.body,List.tail_cons,List.headD_cons,active,
      Nat.pow_add 2 (3*i) 2,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
      Nat.pow_succ 2 (3*i),Nat.mul_assoc,Nat.mul_assoc,←Nat.mul_add]
    have z : b.toNat≤1 := by cases b <;> decide
    have q : 2^2=4 := rfl
    rw [q]
    exact ⟨by omega,congrArg (Nat.mul _) (by omega)⟩

theorem age (h : Emitter P v H) (i w n : Nat) :
    ∃ r, opening P v i+2^(3*i+2)*(7*retry P v i w n) =
      active i (samples P v true i)+2^(3*i+2+w)*r := by
  have a : 2^w ∣ amount P v i + 7*retry P v i w n := by
    rw [retry,Nat.mul_add,←Nat.add_assoc]
    exact Nat.dvd_add (cancels ..)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)
  obtain ⟨r,z⟩ := a
  exact ⟨r, by rw [(portion h i).2,Nat.add_assoc,←Nat.mul_add,z,
    Nat.pow_add 2 (3*i+2),Nat.mul_assoc]⟩

theorem profile (h : Emitter P v H) (i w n : Nat) {a : Int}
    (l : point P v i w n - ↑w ≤ a) :
    run (row P v) (instant P v i w n) a =
      (gate P v).stream (active i (samples P v true i)) (a-↑(instant P v i w n)) := by
  have m := tap_gap P v i w
  rw [point,site] at l
  obtain ⟨r,e⟩ := age h i w n
  have z := (gate P v).periodic (active i (samples P v true i)) (3*i+2+w) r
    (a-↑(instant P v i w n)) (by unfold instant; omega)
  rw [←e,←frame,Ruler.frame,←instant,Int.sub_add_cancel] at z
  exact z

theorem clear (h : Emitter P v H) {i : Nat} (b : samples P v true i=false)
    (w n : Nat) {a : Int} (l : point P v i w n - ↑w ≤ a)
    (u : a ≤ point P v i w n + ↑(3*i+3:Nat)) :
    run (row P v) (instant P v i w n) a = false := by
  rw [profile h i w n l,b,active,Bool.toNat_false,Nat.mul_zero,
    (gate P v).fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
  apply ((gate P v).e.start.after 1).2
  rw [show (gate P v).e.site=0 from rfl]
  have := (radius P v i).1
  rw [point,site,tap] at u
  unfold instant
  omega

theorem two (h : Emitter P v H) (i n : Nat) :
    retry P v i 2 n=4*n+2 := by
  rw [retry,(portion h i).1,wait,wait,wait]
  have := Queue.twice (expanded P v i).tail
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
