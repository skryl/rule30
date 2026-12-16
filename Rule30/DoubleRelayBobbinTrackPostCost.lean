import Rule30.DoubleRelayBobbinTrackPostOrder

/-! An upper bound using only the two input lengths and the
command index. It lets a batch compiler choose all tested ranks
before any of the payload or input bits are known. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Cost
open TrackTriplet (init stream rest first moment arm)
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate)
set_option Elab.async false

def period (p m : Nat) := 2^(m+13)*2^(192*p+284)
def width (p m i : Nat) := 8*m+i*(8*p+12)
def depth (p m i : Nat) := 38+period p m*2^(3*i+1)+34072+i
def duration (p m i : Nat) := period p m*
  (2^(3*i+3*width p m i)+skip (3*i) false+
    (2^(3*i+1)*105+2^(3*i+2)*(35*depth p m i)))
def endAt (p m i n : Nat) :=
  let t := duration p m i
  t+64360*(t+38)+482+(36181+68144*n)+3286

variable {P w : Word} {H : Prop}

theorem app (P : Word) (j : Fin (Latch.table P).size) :
    ((Latch.table P).rules j).length≤8*P.length+12 := by
  have a : ((Latch.table P).rules j).length∈
      (List.ofFn (Latch.table P).rules).map List.length :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  rw [Latch.lengths] at a
  simp only [List.mem_cons,List.not_mem_nil] at a
  rcases a with a|a|a|a|a|a|a|a|a <;> first | contradiction | omega

theorem tape (P w : Word) (i : Nat) : (rest P w i).length≤width P.length w.length i := by
  induction i with
  | zero =>
    change (Weave.input w).length≤_
    rw [Weave.length,width];omega
  | succ i ih =>
    have a := app P (HiddenTile.Ivy.Fifo.cursor (Latch.table P) i)
    unfold width at *
    rw [Nat.succ_mul i (8*P.length+12)]
    rw [rest,HiddenTile.Ivy.Fifo.tick]
    change (HiddenTile.Ivy.Fifo.takeOne _ (rest P w i)).length≤_
    cases e : rest P w i with
    | nil => exact Nat.zero_le _
    | cons b v =>
      rw [e,List.length_cons] at ih
      cases b
      · change v.length≤_;omega
      change (v++(Latch.table P).rules (HiddenTile.Ivy.Fifo.cursor (Latch.table P) i)).length≤_
      rw [List.length_append];omega

theorem grid (P w : Word) : (gate P w).P≤period P.length w.length := by
  rw [TrackUniform.period,TrackTriplet.ticks,period]
  have := TrackUniform.size w
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem moving (h : Latch.Emitter P w H) (i : Nat) :
    first w+moment P w i≤2^(3*i+3*width P.length w.length i)+skip (3*i) false := by
  have f : first w+(arm P w i).elapsed=launch (3*i) (rest P w i) :=
    (ForwardLoom.Spur.Walker.follows (Latch.table P) (init w) i (h.ongoing i)).1
  rw [moment,←Nat.add_assoc,f]
  apply Nat.add_le_add_right
  have a := Rotor.Front.Pair.Compass.Queue.range (3*i) (rest P w i)
  exact Nat.le_trans a.2 (Nat.pow_le_pow_right (by decide) (by
    unfold Rotor.Front.Pair.Compass.Queue.limit
    have := tape P w i;omega))

theorem span (a : Board P w) (i : Nat) (s : a.E≤i) (r : a.R=17036) :
    a.clock.distance (3*i+1)≤depth P.length w.length i := by
  have u : a.clock.distance (3*i+1)≤a.clock.B (3*i+1) :=
    (Odometer.first_spec (a.clock.delta (3*i+1)) (a.clock.B (3*i+1))).1
  have v : a.clock.B (3*i+1)≤38+(gate P w).P*2^(3*i+1)+2*a.R+a.E :=
    (Odometer.first_spec _ _).1
  have := Nat.mul_le_mul_right (2^(3*i+1)) (grid P w)
  unfold depth
  omega

theorem time (h : Latch.Emitter P w H) (a : Board P w) (i : Nat)
    (s : a.E≤i) (r : a.R=17036) :
    tick a.clock P w i≤duration P.length w.length i := by
  rw [date _ h,duration]
  refine Nat.mul_le_mul (grid P w) (Nat.add_le_add (moving h i) ?_)
  rw [Resume.wait,TrackChime.Cycle.pause,extra]
  exact Nat.add_le_add (Nat.mul_le_mul_left _
    (by unfold TrackChime.Cycle.count;split <;> decide))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (span _ _ s r)))

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Cost
