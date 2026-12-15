import Rule30.CompassBellApertureSevenSoundParityClock

/-! A sufficient two-pass condition on any raw tape. It holds
for every binary word on the balanced input, with any number
of extra generations. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Tower.Sentry.Canal.Latch
open SparseTag (Bits)
open Flare.Focus.Path renaming state → stateAt
open Flare.Focus.Path (elapsed)

def entry (v : Bits) := ignite 0 v
def source (v : Bits) (i : Nat) := stateAt Parity.prog v i
def state (v : Bits) (i : Nat) := stateAt program v i

structure Final (v : Bits) (b : Bool) : Prop where
  before : ∀i<visits v,¬Parity.goal.marked (source v i)
  ends : source v (visits v)=Parity.initial [b]
  full : v.length≤visits v
  date : entry v+age v=rank (visits v) b

theorem valid (d : Nat) (w : Bits) : Final (raw d w) (Parity.parity w) :=
  ⟨(path d w).2.1,(path d w).1,Nat.le_trans (Nat.le_add_right _ _) (headroom d w),timed d w⟩

namespace Final
variable {v : Bits} {b : Bool} (h : Final v b)
include h

theorem bound : 4*2^(3*visits v)≤age v ∧ age v<upper (visits v) := by
  have a : entry v≤2^(3*visits v) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range 0 _).2
    apply Nat.pow_le_pow_right (by decide)
    have := h.full
    unfold Rotor.Front.Pair.Compass.Queue.limit
    omega
  have g := h.date
  unfold upper
  have z := Nat.two_pow_pos (3*visits v)
  cases b
  · rw [(rates _).2] at g;omega
  rw [(rates _).1] at g;omega

theorem decision : Parity.marked v ↔ b=true := by
  constructor
  · rintro ⟨i,g⟩
    have l := Nat.le_of_not_lt (fun t => h.before i t g)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Tower.Sentry.Canal.Latch.Scan.add] at g
    change Parity.goal.marked (iterateSource CTS.next (source v (visits v)) k) at g
    rw [h.ends] at g
    cases k with
    | zero => exact Option.some.inj g.2
    | succ k =>
      rw [iterateSource] at g
      cases b
      · exact False.elim (Rotor.Front.Pair.Compass.Queue.silent (p:=Parity.goal)
          (show CTS.halted (CTS.next (Parity.initial [false])) from rfl) k g)
      rfl
  rintro rfl
  refine ⟨visits v,?_⟩
  change Parity.goal.marked (source v (visits v))
  rw [h.ends]
  exact ⟨rfl,rfl⟩

theorem copy {i : Nat} (l : i≤visits v) :
    state v i=Envelope.copy Parity.goal (source v i) :=
  Envelope.history (fun j e => h.before j (Nat.lt_of_lt_of_le e l))

theorem finished : state v (visits v)=CTS.initial program [b] := by
  rw [h.copy (Nat.le_refl _),h.ends];rfl

theorem active {i : Nat} (l : i≤visits v) : ¬CTS.halted (state v i) := by
  intro g
  have e : (state v (i+(visits v-i))).tape=[] := by
    rw [state,Flare.Focus.Path.state,Flare.Focus.Path.plus]
    change (iterateSource CTS.next (state v i) (visits v-i)).tape=[]
    generalize visits v-i=k
    induction k with
    | zero => exact g
    | succ k ih =>
      rw [iterateSource]
      have z : CTS.next (state v i)=state v i := by
        unfold CTS.next; rw [show (state v i).tape=[] from g]
      rw [z]
      exact ih
  rw [Nat.add_sub_of_le l,h.finished] at e
  contradiction

theorem clockAt : elapsed program v (visits v)=age v := by
  rw [elapsed,show stateAt program v (visits v)=CTS.initial program [b] from h.finished]
  change rank (visits v) b-entry v=_
  rw [←h.date,Nat.add_sub_cancel_left]

end Final
end Rule30.Watched.Control.Seven.Edge.Sound.Balance
