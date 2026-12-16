import Rule30.TrackChimeShortCausal

/-! Any finite number of missed stations is harmless if both types
are eventually heard. The first and second stations need not belong
to the same copy of the pair. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

structure Choices where
  one : Nat → Nat
  two : Nat → Nat
  inside : ∀i,one i≤two i
  ahead : ∀i j,i<j → two i≤one j

def advance (t q r : Nat) := t+offset r*q

theorem laterStart {r s : Nat} (t q : Nat) (b : r≤s) : advance t q r≤advance t q s :=
  Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ b)) _

theorem nextCopy (t q r : Nat) (b : 0<q) :
    advance t q r+35*q+3*q<advance t q (r+1) := by
  unfold advance offset
  rw [Nat.mul_succ,Nat.add_mul]
  omega

variable (P w : Word) (x : Row) (c : Choices)

def openingAt (i : Nat) (v : Hands) (r : Nat) :=
  advance (Pulse.due P w i v*Pulse.scale 1) (period P w i) r

def readAt (i : Nat) (v : Hands) :=
  decide (lossAt x (openingAt P w i v (c.one i)) (period P w i)<
    lossAt x (openingAt P w i v (c.two i)+35*period P w i) (period P w i))

def retryWalk : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let v := retryWalk i
    Walker.advance (Latch.table P) i v (readAt P w x c i v)

def emission (i r : Nat) := openingAt P w i (retryWalk P w x c i) r
def receipt (i : Nat) := emission P w x c i (c.two i)+70*period P w i
def result (i : Nat) := readAt P w x c i (retryWalk P w x c i)
def events (t : Nat) := ∃i,result P w x c i=true ∧ receipt P w x c i=t

theorem retries (i : Nat) :
    emission P w x c i (c.one i)+3*period P w i<
      emission P w x c i (c.two i)+35*period P w i ∧
    emission P w x c i (c.two i)+35*period P w i+3*period P w i<receipt P w x c i := by
  have g : emission P w x c i (c.one i)≤emission P w x c i (c.two i) :=
    laterStart _ _ (c.inside i)
  have := (ages P w i).2.2.2
  unfold receipt
  omega

variable {P w} {H : Prop}

theorem resultAt (h : Latch.Emitter P w H) (i : Nat) :
    readAt P w (row P w) c i (TrackTriplet.arm P w i)=TrackTriplet.samples P w i := by
  change decide (lossAt _ (visit P w i (c.one i)) _<
    lossAt _ (partner P w i (c.two i)) _)=_
  rw [(times h i (c.one i)).1,(times h i (c.two i)).2]
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (earlier P w i))

theorem follows (h : Latch.Emitter P w H) (i : Nat) :
    retryWalk P w (row P w) c i=TrackTriplet.arm P w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [retryWalk]
    rw [ih,resultAt c h]
    rfl

theorem obtained (h : Latch.Emitter P w H) (i : Nat) :
    result P w (row P w) c i=TrackTriplet.samples P w i := by
  rw [result,follows c h,resultAt c h]

theorem adjusted (h : Latch.Emitter P w H) (i r : Nat) :
    emission P w (row P w) c i r=beginAt P w (row P w) i+offset r*period P w i := by
  rw [emission,beginAt,follows c h,synced h]
  rfl

theorem calendar (h : Latch.Emitter P w H) (i : Nat) :
    receipt P w (row P w) c i=report P w (row P w) i+offset (c.two i)*period P w i := by
  rw [receipt,adjusted c h,report,Pulse.Pair.finish,period,Nat.add_right_comm]

theorem preserves (h : Latch.Emitter P w H) (i j : Nat) (d : i<j) :
    receipt P w (row P w) c i<emission P w (row P w) c j (c.one j) := by
  have p : period P w i≤period P w j := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by omega))
  have k : offset (c.two i)≤offset (c.one j) := Nat.mul_le_mul_left _ (c.ahead i j d)
  rw [calendar c h,adjusted c h]
  exact Nat.add_lt_add_of_lt_of_le (separated h i j d) (Nat.mul_le_mul k p)

theorem phaseAt (h : Latch.Emitter P w H) (i : Nat) :
    receipt P w (row P w) c i%35=TrackTriplet.arrival P w (adjust w) i%35 := by
  have v := aligned h i
  rw [calendar c h,offset,Nat.mul_assoc]
  omega

end Rule30.TrackChime.Short
