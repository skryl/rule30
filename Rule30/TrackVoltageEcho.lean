import Rule30.TrackVoltageCounter

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

/-! Even two identical pulses at the *right physical separation*
and the two corresponding high samples cannot authenticate a launch.
Every initialization reproduces the entire pair arbitrarily late. -/

open Span (clock stride picture)

def mark (P : Word) (j : Nat) := (clock P).row (2053*2^j)
def gap (P : Word) (j : Nat) := stride P*((2053*(2^20-1))*2^j)

variable (P : Word)

theorem date (j : Nat) : age j ten=2053*2^j := by
  rw [age,Track.Timing.ten_body,Nat.mul_comm]

theorem pulse (j : Nat) : Alarm P (mark P j) ∧ sense P j (mark P j)=true := by
  rw [mark,←date]
  have l : Span.Closed ten := Or.inr ⟨true::List.replicate 8 false,rfl⟩
  have b : (age j ten).log2=j+11 := Span.top l j
  have v : sense P j ((clock P).row (age j ten))=true := voltage P j ten
  exact ⟨⟨_,Span.visible P _,by rw [Span.bottom];exact ⟨b,v⟩⟩,v⟩

theorem separation (j : Nat) : frame (mark P j) (gap P j)=mark P (j+20) := by
  rw [mark,mark,gap,show stride P=(clock P).P from rfl,←Clock.add]
  apply congrArg (clock P).row
  rw [←Nat.add_mul,Nat.pow_add,Nat.mul_comm (2^j),←Nat.mul_assoc,
    show 2053+2053*(2^20-1)=2053*2^20 by decide]

theorem genuine (w : Word) (j : Nat) (x : Row)
    (h : Run P ((Span.code P).row (Weave.input w)) j x) (e : Alarm P x) :
    x=mark P j := by
  rw [Span.encoded] at h
  obtain ⟨_,rfl⟩ := (Span.path P w j x).mp ((walk P w j x).mp h)
  have d := (physical P w j).mp ((ring P w j).mp e)
  rw [picture,d,date,mark]

theorem spurious (v : Word) (d : Nat) :
    ∃j t,d≤t ∧ frame ((Span.code P).row v) t=mark P j ∧
      frame ((Span.code P).row v) (t+gap P j)=mark P (j+20) := by
  let j := age 0 v+d
  have l : j≤2053*2^j := by
    have := Nat.lt_two_pow_self (n:=j)
    omega
  obtain ⟨t,a,h⟩ := Span.later P _ _ _ l
  rw [Span.encoded]
  exact ⟨j,t,a,h,by rw [Ruler.add,h];exact separation P j⟩

end Rule30.TrackSignal.Beacon
