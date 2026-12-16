import Rule30.TagRelayApexShuttleUniform

/-! The final ten FIFO visits and the terminal command still work with
independent edits on the generated controls. The same literal loader
and finite patch serve all continuations of that experiment. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
open Rotor.Front.Pair.Compass.DoubleTape
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed)
open HiddenTile.Ivy.Fifo (Word)
open Serial (Edits)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

def west := drive (Terminal.closing goal) Two.Feedback.Five.Velocity.arm
def Ten (x : Row) (i : Nibble) := Ready x (Stream.prefixRow program 0 10 west) i
def arrival (u : Word) := run (work u) (541959*u.length)

theorem tail (v : Word) (k n : Nat) (a : k+n≤18) :
    Stream.take (commands (jobs v)) (v.length+k) n=Stream.take program k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h : jobs v (v.length+k)=table (slot k) := by
      rw [jobs,Nat.mod_eq_of_lt (by unfold period;omega),if_neg (by omega),Nat.add_sub_cancel_left]
    rw [Stream.take,Stream.take,Nat.add_assoc,ih _ (by omega),commands,h]
    rfl

theorem open_ten (u : Word) : Ten (arrival u) (label u.reverse u.length) := by
  rw [Ten,arrival,←Terminal.clock (jobs u.reverse) u.length,label,
    ←Terminal.advance (jobs u.reverse) u.length waiting]
  apply Sequence.send
  rw [work,Terminal.seed,Stream.prefixRow,steps,Stream.take_add,Nat.zero_add,
    Sequence.lay_append]
  have h := tail u.reverse 0 10 (by decide)
  rw [Nat.add_zero,List.length_reverse] at h
  rw [h]
  exact placed _ _

variable {x : Row} {i : Nibble}

theorem Ten.hold (h : Ten x i) (e : Edits) {k : Nat} (a : k≤10) :
    Ready (Serial.frame x e k) (Stream.prefixRow program k (10-k) west) (Shuttle.state i e k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have s := ih (by omega)
    rw [show 10-k=10-(k+1)+1 by omega] at s
    have z : Ready (Serial.frame x e k)
        (drive (table (slot k)) (Stream.prefixRow program (k+1) (10-(k+1)) west))
        (Shuttle.state i e k) := s
    have g : Serial.read (Serial.frame x e k)=sense (Shuttle.state i e k) := Pin.generated z
    rw [Serial.frame,Serial.applyAt,g]
    have q := Pin.selected z ((e k).getD (sense (Shuttle.state i e k)))
    rw [Shuttle.selected] at q
    exact q

theorem Ten.generated (h : Ten x i) (e : Edits) {k : Nat} (a : k<10) :
    Retry.sent x e k=sense (Shuttle.state i e k) := by
  have s := h.hold e (show k≤10 by omega)
  rw [show 10-k=10-(k+1)+1 by omega] at s
  have z : Ready (Serial.frame x e k)
      (drive (table (slot k)) (Stream.prefixRow program (k+1) (10-(k+1)) west))
      (Shuttle.state i e k) := s
  rw [Retry.sent,Serial.read]
  exact Pin.generated z

theorem Ten.read (h : Ten x i) (e : Edits) {k : Nat} (a : k≤10) :
    inspect x e k=Shuttle.position i e k := by
  rw [inspect,Spool.read_phase (h.hold e a)]
  rfl

theorem Ten.project (h : Ten x i) (e : Edits) :
    Remote.Terminal (Serial.frame x e 10) 541959
      (!(Terminal.hit goal (Shuttle.state i e 10))) := by
  have s : Ready (Serial.frame x e 10) (drive (Terminal.closing goal) Two.Feedback.Five.Velocity.arm)
      (Shuttle.state i e 10) := h.hold e (by decide)
  have g := Pin.send s
  rw [←act,Terminal.projection] at g
  have c := Terminal.coded (Terminal.hit goal (Shuttle.state i e 10))
  exact ⟨g.base,(g.word 0 (Nat.lt_trans (by decide) c.1)).symm.trans c.2.1,
    (g.word 1 c.1).symm.trans c.2.2⟩

end Rule30.TagRelay.Apex.Pin.Shuttle.Load.Uniform
