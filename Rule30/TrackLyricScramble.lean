import Rule30.TrackLyricLift

/-! A nuisance letter that the first halving sweep discards.
For the same editable 010 latch program, either value of this letter
is compatible with either eventual outcome, at arbitrarily large lengths. -/
namespace Rule30.TrackLyric.Lift
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Track.Latch (machine)
open Track.Latch.Pair (payload word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1800

def marked (h : Nat) (b d : Bool) := false::d::(grow (h+1) (word b)).drop 2
def prepared (h : Nat) (b d : Bool) := (false,marked h b d)
def supplied (h : Nat) (b d : Bool) := Weave.input (marked h b d)

private theorem replicate (n : Nat) :
    spread (List.replicate n false)=List.replicate (2*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_succ]
    change false::false::spread (List.replicate n false)=_
    rw [ih]
    rfl

theorem leading (h : Nat) :
    grow h [false,false]=List.replicate (2*2^h) false := by
  induction h with
  | zero => rfl
  | succ h ih => rw [grow,ih,replicate,Nat.pow_succ,Nat.mul_comm (2^h) 2]

theorem decompose (h : Nat) (b : Bool) :
    grow (h+1) (word b)=false::false::(grow (h+1) (word b)).drop 2 := by
  rw [show word b=[false,false]++[b,false,false] by rfl,append,leading,
    show 2*2^(h+1)=2*2^(h+1)-2+2 by have := Nat.two_pow_pos (h+1);omega,
    List.replicate_succ,List.replicate_succ]
  rfl

theorem pattern (h : Nat) (b d : Bool) :
    marked h b d=false::d::(List.replicate (2*2^(h+1)-2) false++grow (h+1) [b,false,false]) := by
  rw [marked,show word b=[false,false]++[b,false,false] by rfl,append,leading,
    List.drop_append_of_le_length (by rw [List.length_replicate];have := Nat.two_pow_pos (h+1);omega),
    List.drop_replicate]

theorem restore (h : Nat) (b : Bool) : marked h b false=grow (h+1) (word b) :=
  (decompose h b).symm

theorem markedSize (h : Nat) (b d : Bool) : (marked h b d).length=5*2^(h+1) := by
  have e : (marked h b d).length=(marked h b false).length := rfl
  rw [e,restore,size,show (word b).length=5 by rfl,Nat.mul_comm]

theorem erased (h : Nat) (b d : Bool) :
    (machine payload).turn (prepared h b d)=seed h b := by
  have e : Track.thin (marked h b d)=Track.thin (marked h b false) := rfl
  have f : (marked h b d).length=(marked h b false).length := rfl
  rw [prepared,Track.Latch.halve,e,f,restore]
  rw [grow,(expand _).1,(expand _).2,decide_eq_false (by omega)]
  rfl

theorem arrives (h : Nat) (b d : Bool) :
    iterateSource CTS.next (Track.Latch.initial payload (marked h b d))
      (200*(2^(h+1)-1))=Track.Latch.initial payload (word b) := by
  have a := Weave.step (machine payload).compile (prepared h b d)
  rw [Weave.Machine.exactly,erased] at a
  have u : 200*(2^(h+1)-1)=Weave.cost (machine payload).compile (prepared h b d)
      +200*(2^h-1) := by
    rw [prepared,cost,markedSize,Nat.pow_succ]
    have := Nat.two_pow_pos h
    omega
  change iterateSource CTS.next (Weave.start (machine payload).compile (prepared h b d))
    (200*(2^(h+1)-1))=_
  rw [u,Code.plus,a]
  exact recover h b

theorem markedWide (h : Nat) (d : Bool) (i : Nat) :
    2≤((machine payload).state (prepared h true d) i).2.length := by
  cases i with
  | zero =>
    change 2≤(marked h true d).length
    rw [markedSize]
    have := Nat.two_pow_pos (h+1)
    omega
  | succ i =>
    rw [Nat.add_comm i,Weave.Machine.advance]
    change 2≤((machine payload).state ((machine payload).turn (prepared h true d)) i).2.length
    rw [erased]
    exact wide h i

theorem running (h : Nat) (d : Bool) (k : Nat) :
    12≤(line program (supplied h true d) k).length :=
  Nat.le_trans (Nat.mul_le_mul_left 6 (Track.Latch.Width.live_count payload
    (prepared h true d) (markedWide h d) k))
    (Track.Latch.Order.guarded payload (marked h true d) k).enough

theorem recurring (h : Nat) (d : Bool) (i : Nat) :
    (line program (supplied h false d) (200*2^(h+1)+40*i)).length=8 := by
  change (iterateSource CTS.next (Track.Latch.initial payload (marked h false d))
    (200*2^(h+1)+40*i)).tape.length=8
  have := Nat.two_pow_pos (h+1)
  rw [show 200*2^(h+1)=200*(2^(h+1)-1)+200 by omega,Nat.add_assoc,Code.plus,
    arrives,Code.plus,Track.Latch.Pair.latched,Track.Latch.cycle]
  rfl

end Rule30.TrackLyric.Lift
