import Rule30.DoubleRelayBobbinTrackQuietRelayShort

/-! All four residue classes of an authentic upper corridor. The
ordinary moving head and the first eastern pair suffice. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open Spare (Slot atRay duration)
set_option Elab.async false

def depth (d : Nat) := d/4-1
def pad (d : Nat) : Int := if d%4=3 then 1 else 2
def accept (d : Nat) (b : Bool) := if d%4=0 then b else !b

structure Head (x : Row) (a : Int) (d : Nat) (b : Bool) : Prop where
  room : 4≤d
  first : x a=true
  pin : d%4≠3 → x (a+1)=false
  bit : x (a+pad d)=b
  gap : ∀j,a+pad d<j → j<a+pad d+↑d → x j=false
  mark : x (a+pad d+↑d)=true
  next : x (a+pad d+↑d+1)=true

variable {x : Row} {a : Int} {d : Nat} {b : Bool}

theorem Head.short (h : Head x a d b) (v : d%4=3) : Short x a (depth d) b := by
  have e : pad d=1 := if_pos v
  have l := h.room
  have t : a+2*↑(duration (depth d))=a+pad d+↑d := by unfold duration depth;omega
  exact ⟨h.first,by rw [←e,h.bit],fun i p q => h.gap _ (by omega) (by omega),t.symm ▸ h.mark⟩

theorem Head.slot (h : Head x a d b) (v : d%4≠3) : Slot x a (depth d) b := by
  have e : pad d=2 := if_neg v
  have l := h.room
  exact ⟨h.first,h.pin v,by rw [←e,h.bit],
    fun i p q => h.gap _ (by omega) (by unfold Spare.distance depth at q;omega)⟩

theorem Head.valid (h : Head x a d b) (s : Nat) (l : s<duration (depth d)) :
    (atRay x a s 0 || atRay x a s 1)=true ∧ (s%2=0 → atRay x a s 0=true) := by
  by_cases e : d%4=3
  · exact (h.short e).guard _ l
  exact (h.slot e).aperture _ l

theorem Head.control (h : Head x a d b) (e : d%4≠3) :
    Spare.pulse x a (depth d) b=accept d b := by
  have l := h.room
  have p : pad d=2 := if_neg e
  have q : a+↑(Spare.distance (depth d))+↑(d%4)=a+pad d+↑d := by
    unfold Spare.distance depth
    omega
  unfold Spare.pulse Spare.vote accept
  by_cases g : d%4=0
  · rw [show a+↑(Spare.distance (depth d))=a+pad d+↑d by omega,h.mark,if_pos g]
    cases b <;> simp
  rw [if_neg g,h.gap _ (by unfold Spare.distance depth;omega) (by omega)]
  rcases (show d%4=1 ∨ d%4=2 by omega) with f|f
  · rw [show a+↑(Spare.distance (depth d))+1=a+pad d+↑d by omega,h.mark]
    cases b <;> simp
  rw [show a+↑(Spare.distance (depth d))+2=a+pad d+↑d by omega,h.mark]
  cases b <;> simp

theorem Head.read (h : Head x a d b) : atRay x a (duration (depth d)) 0= !accept d b := by
  by_cases e : d%4=3
  · rw [(h.short e).result,accept,if_neg (by omega)]
    simp
  rw [(h.slot e).result,h.control e]

theorem Head.hit (h : Head x a d b) (e : d%4=0) :
    let s := duration (depth d)-2
    (∀t<s,atRay x a t 3=false) ∧ atRay x a s 3=true ∧ atRay x a s 2= !b := by
  have l := h.room
  have p : pad d=2 := if_neg (by omega)
  exact ((h.slot (by omega)).prepare (by
    rw [show a+↑(Spare.distance (depth d))=a+pad d+↑d by unfold Spare.distance depth;omega,
      h.mark])).detect

theorem Head.flip (h : Head x a d b) : Head (Beam.veto x 0 (a+pad d)) a d (!b) := by
  have w : 0<pad d := by unfold pad;split <;> omega
  have t := h.room
  refine ⟨t,?_,?_,?_,?_,?_,?_⟩
  · rw [Beam.veto,if_neg (by omega),run,h.first]
  · intro e
    rw [Beam.veto,if_neg (by unfold pad;rw [if_neg e];omega),run,h.pin e]
  · rw [Beam.veto,if_pos rfl,run,h.bit]
  · intro j l q
    rw [Beam.veto,if_neg (by omega),run,h.gap j l q]
  · rw [Beam.veto,if_neg (by omega),run,h.mark]
  rw [Beam.veto,if_neg (by omega),run,h.next]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
