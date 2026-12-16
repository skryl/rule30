import Rule30.DoubleRelayBobbinTrackLatchPair
import Rule30.DoubleRelayBobbinTrackLatchOrderGuard

/-! The two opposite outcomes of the five-letter latch example
survive any number of doublings with interleaved low bits. Each
doubling costs exactly one additional halving sweep. -/
namespace Rule30.TrackLyric.Lift
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Track.Latch (machine)
open Track.Latch.Pair (payload word)
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500

def spread (w : Word) := w.flatMap (fun b => [b,false])

def grow : Nat → Word → Word
  | 0,w => w
  | h+1,w => spread (grow h w)

theorem expand (w : Word) :
    (spread w).length=2*w.length ∧ Track.thin (spread w)=w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    change (b::false::spread w).length=_ ∧ b::Track.thin (spread w)=_
    rw [ih.2,List.length_cons,List.length_cons,List.length_cons,ih.1]
    exact ⟨by omega,rfl⟩

theorem size (h : Nat) (w : Word) : (grow h w).length=2^h*w.length := by
  induction h with
  | zero => simp [grow]
  | succ h ih =>
    rw [grow,(expand _).1,ih,Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc]

theorem append (h : Nat) (u v : Word) : grow h (u++v)=grow h u++grow h v := by
  induction h with
  | zero => rfl
  | succ h ih => rw [grow,grow,grow,ih,spread,List.flatMap_append];rfl

def seed (h : Nat) (b : Bool) := (false,grow h (word b))

theorem step (h : Nat) (b : Bool) :
    (machine payload).turn (seed (h+1) b)=seed h b := by
  rw [seed,grow,Track.Latch.halve,(expand _).1,(expand _).2,decide_eq_false (by omega)]
  rfl

theorem cost (w : Word) : Weave.cost (machine payload).compile (false,w)=20*w.length := by
  have m : (Weave.middle (Weave.stream (machine payload).compile (false,w))).length=
      12*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change (Weave.record (some b)++(Weave.record none++
        Weave.middle (Weave.stream (machine payload).compile (false,w)))).length=_
      rw [List.length_append,List.length_append,ih,List.length_cons,
        show (Weave.record (some b)).length=8 by cases b <;> rfl,
        show (Weave.record none).length=4 by rfl]
      omega
  rw [Weave.cost,m]
  change 8*w.length+12*w.length=_
  omega

theorem recover (h : Nat) (b : Bool) :
    iterateSource CTS.next (Track.Latch.initial payload (grow h (word b)))
      (200*(2^h-1))=Track.Latch.initial payload (word b) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have a := Weave.step (machine payload).compile (seed (h+1) b)
    rw [Weave.Machine.exactly,step] at a
    have d : 200*(2^(h+1)-1)=Weave.cost (machine payload).compile (seed (h+1) b)
        +200*(2^h-1) := by
      rw [seed,cost,size,show (word b).length=5 by rfl,Nat.pow_succ]
      have := Nat.two_pow_pos h
      omega
    change iterateSource CTS.next (Weave.start (machine payload).compile (seed (h+1) b))
      (200*(2^(h+1)-1))=_
    rw [d,Code.plus,a]
    exact ih

theorem wide (h i : Nat) : 2≤((machine payload).state (seed h true) i).2.length := by
  induction h generalizing i with
  | zero => exact Track.Latch.Pair.wide i
  | succ h ih =>
    cases i with
    | zero =>
      change 2≤(grow (h+1) (word true)).length
      rw [size,show (word true).length=5 by rfl]
      have := Nat.two_pow_pos (h+1)
      omega
    | succ i =>
      rw [Nat.add_comm i,Weave.Machine.advance]
      change 2≤((machine payload).state ((machine payload).turn (seed (h+1) true)) i).2.length
      rw [step]
      exact ih i

def program := Track.Latch.table payload
def tape (h : Nat) (b : Bool) := Weave.input (grow h (word b))

theorem negative (h k : Nat) : 12≤(line program (tape h true) k).length :=
  Nat.le_trans (Nat.mul_le_mul_left 6 (Track.Latch.Width.live_count payload
    (seed h true) (wide h) k)) (Track.Latch.Order.guarded payload (grow h (word true)) k).enough

theorem positive (h i : Nat) :
    (line program (tape h false) (200*2^h+40*i)).length=8 := by
  change (iterateSource CTS.next (Track.Latch.initial payload (grow h (word false)))
    (200*2^h+40*i)).tape.length=8
  have := Nat.two_pow_pos h
  rw [show 200*2^h=200*(2^h-1)+200 by omega,Nat.add_assoc,Code.plus,
    recover,Code.plus,Track.Latch.Pair.latched,Track.Latch.cycle]
  rfl

end Rule30.TrackLyric.Lift
