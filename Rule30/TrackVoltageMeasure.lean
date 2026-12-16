import Rule30.TrackVoltageRaw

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

/-! No reference bit, queue or persistent counter is passed between
visits. Each visit still measures an unbounded edge and schedules
a delay. The sample occurs inside that delay on a live command. -/
open Span (picture rank edge fetch stride)

variable (P : Word)

def respond (x : Row) (j m : Nat) : Option Nat :=
  if sense P j x then
    if m=j+2 then none else some (2^j+2^m*body (fetch P j x))
  else some (3*2^j)

def Move (x : Row) (z : Option Nat) :=
  ∃a, Center.Edge x (edge P a) ∧ respond P x (rank a) a.log2=z

def Alarm (x : Row) :=
  ∃a, Center.Edge x (edge P a) ∧ a.log2=rank a+11 ∧ sense P (rank a) x=true

def Run (x : Row) : Nat → Row → Prop
  | 0,y => y=x
  | j+1,y => ∃z d, Run x j z ∧ Move P z (some d) ∧ y=frame z (stride P*d)

def Hit (x : Row) (j : Nat) := ∃y,Run P x j y ∧ Alarm P y

theorem measure (w : Word) (j : Nat) (z : Option Nat) :
    Move P (picture P w j) z ↔ Span.Action P (picture P w j) z := by
  have g : ∀n, Center.Edge (picture P w j) (edge P n) →
      respond P (picture P w j) (rank n) n.log2 =
      Span.answer P (rank n) n.log2 (picture P w j) := by
    intro n h
    rw [picture,Span.exposed P (b:=age j (atRank P w j).tape) h,Span.bottom,
      respond,Span.answer,Span.done,Span.wait,direct]
    cases sense P j ((Span.clock P).row (age j (atRank P w j).tape)) <;> simp
  constructor <;> rintro ⟨n,h,q⟩
  · exact ⟨n,h,(g n h).symm.trans q⟩
  exact ⟨n,h,(g n h).trans q⟩

theorem ring (w : Word) (j : Nat) :
    Alarm P (picture P w j) ↔ Ring P (picture P w j) := by
  have g : ∀n, Center.Edge (picture P w j) (edge P n) →
      Span.sample P (rank n) (picture P w j)=sense P (rank n) (picture P w j) := by
    intro n h
    rw [picture,Span.exposed P (b:=age j (atRank P w j).tape) h,Span.bottom,direct]
  constructor <;> rintro ⟨n,h,l,q⟩
  · exact ⟨n,h,l,(g n h).trans q⟩
  exact ⟨n,h,l,(g n h).symm.trans q⟩

end Rule30.TrackSignal.Beacon
