import Rule30.TrackSyncGate

/-! The contact is strictly inside a live phase-four command.
On the ten-bit warning branch the head is the actual X0 that was
written ten steps earlier. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue.Flare.Focus.Path (elapsed state live)
variable {h : Nat} {w : Word} {b : Bool}

theorem phase (h : Nat) : index h%8=4 := by
  have t := (count h).2
  omega

theorem active (h : Nat) :
    0<Queue.body (TrackBeacon.put payload (index h) true) := by
  have v : HiddenTile.Ivy.Fifo.cursor table (index h)=⟨4,by decide⟩ :=
    Fin.ext (phase h)
  change 0<Queue.body (table.rules (HiddenTile.Ivy.Fifo.cursor table (index h)))
  rw [v]
  decide

theorem Good.span (g : Good h w b) :
    Unison.elapsed table (Weave.input w) (index h)<duration h w ∧
    duration h w<Unison.elapsed table (Weave.input w) (index h+1) := by
  rw [g.time]
  refine ⟨Nat.lt_add_of_pos_right (Nat.two_pow_pos _),?_⟩
  suffices start w+(Unison.elapsed table (Weave.input w) (index h)+2^address h)<
      start w+Unison.elapsed table (Weave.input w) (index h+1) from Nat.lt_of_add_lt_add_left this
  rw [←Nat.add_assoc,start,Unison.absolute,Unison.absolute]
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp g.reached
  change Queue.launch (address h) (queue payload w (index h))+2^address h<
    Queue.launch (3*(index h+1)) (queue payload w (index h+1))
  rw [TrackBeacon.step e,e,show 3*(index h+1)=address h+3 by unfold address;omega,Queue.added,
    ←Queue.pop (address h) (!b) u]
  cases b
  · have l := Nat.mul_pos (Nat.two_pow_pos (Queue.limit (address h+3) u)) (active h)
    simp only [Bool.not_false,Queue.skip,↓reduceIte]
    omega
  have l := Nat.two_pow_pos (address h+1)
  simp only [Bool.not_true,Queue.skip,Bool.false_eq_true,↓reduceIte]
  omega

theorem Good.inside (n : Nat) (g : Good h w b) :
    let c := computer h w n
    let steps := elapsed table (Weave.input w)
    c.P*steps (index h)<due h ∧ due h<c.P*steps (index h+1) := by
  have a := (computer h w n).positive
  rw [←g.timeAt n]
  exact ⟨Nat.mul_lt_mul_of_pos_left g.span.1 a,Nat.mul_lt_mul_of_pos_left g.span.2 a⟩

theorem Good.commands (g : Good h w b) (i : Nat) (l : i≤index h) :
    Queue.Flare.Focus.Path.live table (Weave.input w) (i+1) :=
  fun j e => g.live j (by omega)

end Rule30.TrackSync
