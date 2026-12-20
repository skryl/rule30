import Rule30.TrackSpoolSpindleBurstFixed
import Rule30.TrackSpoolSwitchCommand

/-!
At the end of the first high-phase serialization the accepted,
generated X bytes form the padding-preserving representation of
the next controller input. The controller theorem identifies that
representation. No loop back to a fresh bank is asserted.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (depth)
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

def exitTape (P u : Word) := highZ P (seed P u) (depth u) u.length
def resume (P u : Word) := Switch.Command.unpack (exitTape P u).tape

theorem selected (P u : Word) (h : Nat) (g : u.length%2^(h+2)=2^h) :
    exitTape P u=Switch.source P (Track.Select P u h) := by
  have l : 0<u.length := by
    have d := Nat.mod_le u.length (2^(h+2))
    rw [g] at d
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos h) d
  have y := through P l (Nat.le_refl (limit u))
  have v : limit u=2*(h+2) := by
    rw [limit,depth,Switch.Command.exactDepth g];omega
  dsimp only at y
  rw [observe,if_pos (show limit u=2*depth u+2 by rfl),Code.source,v,Switch.source,
    Weave.at_round,Weave.Machine.simulated,Track.selected _ _ h g] at y
  exact y

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

theorem command {w : List α} {u : Word}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (ready : Track.Ready c w) (loaded : a.Represents c w u) :
    let P := a.program c
    let v := resume P u
    exitTape P u=Switch.source P v ∧
      (if Track.kind c w = .halt then ∃n,v=List.replicate n false
       else a.Represents c (Track.step c w) v) := by
  obtain ⟨h,l,q⟩ := a.simulate c ne ready loaded
  dsimp only
  rw [resume,selected _ _ h l,
    show (Switch.source (a.program c) (Track.Select (a.program c) u h)).tape=
      Weave.input (Track.Select (a.program c) u h) from rfl,Switch.Command.recover]
  exact ⟨rfl,q⟩

theorem fixedInput {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    let x := DoubleRelay.Bobbin.Universal.number p s
    let w := Switch.Universal.word x
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    let y := seed Track.Fixed.P w
    (∀i,i≤limit w →
      observe Track.Fixed.P y (depth w) w.length i=iterateSource CTS.next c (Code.elapsed c i)) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) := by
  intro x w c y
  let a := Weave.Counter.Small.symbols DoubleRelay.Bobbin.Universal.size
  let d := Weave.Counter.Small.machine DoubleRelay.Bobbin.Universal.program
  have l : w≠[] := a.nonempty d (a.represents d (Weave.Counter.Small.present (Track.Fixed.start x)))
  exact ⟨fun _ g => fixed w (List.length_pos_iff.mpr l) g,Track.Fixed.correct p s⟩

end Rule30.TrackSpool.Spindle.Burst
