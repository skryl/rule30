import Rule30.DoubleRelayBobbinTrackBinaryExact
import Rule30.DoubleRelayBobbinUniversalLiteral

/-! Exact sizes for the eight-rule fixed interpreter. The first
instruction on the shortest halt input makes 65 cell-controller
passes and doubles the array from 2^20 to 2^21 letters. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Weave.Counter.Small (symbols)
open Track.Binary (payload input)
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem logarithm {n k : Nat} (h : n≠0) (a : 2^k≤n) (b : n<2^(k+1)) :
    n.log2=k := Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt h).mpr b))
      ((Nat.le_log2 h).mpr a)

private theorem bits : (823543:Nat).log2=19 :=
  logarithm (by decide) (by decide) (by decide)

theorem binary_base : (symbols size).B=2097152 := by
  rw [size_eq,Track.Alphabet.B,Track.Alphabet.h]
  change 2^((672986:Nat).log2+1+1)=_
  rw [show (672986:Nat).log2=19 from logarithm (by decide) (by decide) (by decide)]

private theorem running : Weave.Counter.stopping program entry=false := by
  cases e : Weave.Counter.stopping program entry with
  | false => rfl
  | true => exact False.elim (active tiny ⟨0,0,0⟩ ((Weave.Counter.halting program exampleStart).mp e))

theorem binary_payload : (payload program).length=3518437309546496 := by
  rw [Track.Binary.payload_exact program entry running,binary_base]

theorem binary_lengths : (List.ofFn (Track.Binary.source program).rules).map List.length=
    [12,12,8,8,12,28147498476371972,0,0] := by
  change (Track.Shape.appendants (payload program)).map List.length=_
  rw [Track.Shape.lengths,binary_payload]

theorem binary_input (n : Nat) :
    let count := 2^(n.log2+1)
    (input program ⟨entry,n,0⟩).length=
      8*((count+1)*3518437309546496+(count*33554432+37748736)) := by
  have a : ¬Two.stopped program ⟨entry,n,0⟩ := by
    intro h
    have g := (Weave.Counter.halting program ⟨entry,n,0⟩).mpr h
    change Weave.Counter.stopping program entry=true at g
    rw [running] at g
    exact Bool.noConfusion g
  dsimp only
  rw [Track.Binary.input_exact program _ a,binary_payload,binary_base,
    Weave.Counter.width,Weave.Counter.level,Nat.max_zero]

theorem exampleWidth : (input program exampleStart).length=29514819791333967790080 := by
  change (input program ⟨entry,number tiny ⟨0,0,0⟩,0⟩).length=_
  rw [binary_input,show number tiny ⟨0,0,0⟩=823543 from exampleInput.2.1,bits]

theorem exampleFirst :
    let cells := iterateSource (Track.step (Weave.Counter.Small.machine program))
      (Weave.Counter.Small.input exampleStart) 65
    cells.length = 2097152 ∧
    Weave.Counter.read (cells.map Weave.Counter.Small.expand)=
      some (Two.step program exampleStart) ∧
    (Two.step program exampleStart).pc.val=4 ∧
    (Two.step program exampleStart).x=823542 ∧ (Two.step program exampleStart).y=0 := by
  let k := Weave.Counter.level exampleStart
  have l : k=19 := by
    rw [show k=Weave.Counter.level exampleStart from rfl,Weave.Counter.level,exampleInput.2.1,
      exampleInput.2.2,Nat.max_zero,bits]
  have t : Weave.Counter.duration program exampleStart k=65 := by rw [l];decide +kernel
  have width : Weave.Counter.width (k+1)=2097152 := by rw [l];decide +kernel
  have a := (Weave.Counter.instruction program exampleStart k
    (Weave.Counter.fits_compact exampleStart) (active tiny ⟨0,0,0⟩)).2
  rw [t] at a
  dsimp only
  rw [←List.length_map (f:=Weave.Counter.Small.expand),Weave.Counter.Small.simulate,
    Weave.Counter.compact,a,Weave.Counter.length,width,
    Weave.Counter.decode_config _ _ (Weave.Counter.nextFits _ _ _ (Weave.Counter.fits_compact _))]
  exact ⟨rfl,rfl,by decide +kernel⟩

end Rule30.DoubleRelay.Bobbin.Universal
