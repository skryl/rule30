import Rule30.TrackChimeShortTap

/-! Six-sample vertical probes, one eight-cell guard and the
unmodified literal input. Neither the moving clock nor its taps
appear in the executable command observer. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open ForwardLoom.Spur
open Walker (Hands)
open Pulse (due scale)
open Pulse.Pair (other finish)
open TrackUniform (gate retry)
set_option Elab.async false
set_option maxHeartbeats 1500000

def sample (P w : Word) (x : Row) (i : Nat) (v : Hands) :=
  race x (due P w i v*scale 1) (Pulse.Pair.span P w 1 i)

def walk (P w : Word) (x : Row) : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let v := walk P w x i
    Walker.advance (Latch.table P) i v (sample P w x i v)

def beginAt (P w : Word) (x : Row) (i : Nat) :=
  due P w i (walk P w x i)*scale 1
def heard (P w : Word) (x : Row) (i : Nat) := sample P w x i (walk P w x i)
def report (P w : Word) (x : Row) (i : Nat) :=
  finish (beginAt P w x i) (Pulse.Pair.span P w 1 i)
def trace (P w : Word) (x : Row) (t : Nat) :=
  ∃i,heard P w x i=true ∧ report P w x i=t

variable {P w : Word} {H : Prop} {n : Nat}

theorem synced (h : Latch.Emitter P w H) (i : Nat) :
    walk P w (row P w) i=TrackTriplet.arm P w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk]
    rw [ih]
    have z : sample P w (row P w) i (TrackTriplet.arm P w i)=TrackTriplet.samples P w i :=
      winner h i
    rw [z]
    rfl

theorem read (h : Latch.Emitter P w H) (i : Nat) :
    heard P w (row P w) i=TrackTriplet.samples P w i := by
  rw [heard,synced h]
  exact winner h i

theorem timed (h : Latch.Emitter P w H) (i : Nat) :
    beginAt P w (row P w) i=
    (gate P w).P*(TrackTriplet.first w+TrackTriplet.moment P w i+retry i)*scale 1 := by
  rw [beginAt,synced h,Pulse.dated]

theorem interval (h : Latch.Emitter P w H) (i : Nat) :
    beginAt P w (row P w) i=Cycle.Board.base P w i*scale 1+70*Pulse.Pair.span P w 1 i := by
  rw [timed h,TrackUniform.delay,Nat.mul_add,Nat.mul_left_comm _ 140,
    Nat.add_mul,Nat.mul_assoc 140,Pulse.Pair.size]
  change _+140*(TrackUniform.stepSize P w i*scale 1)=_
  unfold Cycle.Board.base
  omega

theorem windows (P w : Word) (x : Row) (i : Nat) :
    beginAt P w x i+5+2*Pulse.Pair.span P w 1 i<other (beginAt P w x i) (Pulse.Pair.span P w 1 i) ∧
    other (beginAt P w x i) (Pulse.Pair.span P w 1 i)+5+2*Pulse.Pair.span P w 1 i<report P w x i := by
  have := Pulse.Pair.long P w 1 i
  unfold other report finish
  omega

theorem separated (h : Latch.Emitter P w H) (i j : Nat) (p : i<j) :
    report P w (row P w) i<beginAt P w (row P w) j := by
  have b : Cycle.Board.base P w i*scale 1≤Cycle.Board.base P w j*scale 1 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_of_lt (TrackTriplet.increasing P w p)) _))
  have f : 8*Pulse.Pair.span P w 1 i≤Pulse.Pair.span P w 1 j := by
    rw [Pulse.Pair.span,Pulse.Pair.span,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v := Pulse.Pair.long P w 1 i
  rw [report,finish,interval h,interval h]
  omega

theorem aligned (h : Latch.Emitter P w H) (i : Nat) :
    report P w (row P w) i%35=TrackTriplet.arrival P w (adjust w) i%35 := by
  have z := TrackUniform.phase h 0 i
  rw [TrackUniform.delivery,TrackUniform.date h] at z
  unfold TrackUniform.turn at z
  rw [report,finish,timed h,Nat.add_mod,Pulse.aligned]
  omega

theorem detect (h : Latch.Emitter P w H) :
    TrackChime.Trio.locked (trace P w (row P w)) ↔ H := by
  have v (i j : Nat) (u : i<j) : report P w (row P w) i<report P w (row P w) j :=
    Nat.lt_of_lt_of_le (separated h i j u) (Nat.le_add_right _ _)
  obtain ⟨_,r⟩ := Pulse.Pair.records _ _ (read h) v (aligned h)
  unfold trace
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem script (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    TrackChime.Trio.locked (trace Latch.Script.P (Latch.Script.word q s)
      (row Latch.Script.P (Latch.Script.word q s))) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  detect (Latch.Script.correct q s)

end Rule30.TrackChime.Short
