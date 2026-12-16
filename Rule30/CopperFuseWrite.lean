import Rule30.CopperFuseCode

/-! At the shared command all four tapes are fully generated. The two short
branches have already rewritten the entire queue once more. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
set_option maxRecDepth 3000 in
theorem startScript (b : Bool) : script 0 (initial b)=(0,record true b) := by
  cases b <;> decide +kernel

theorem secondScript (b : Bool) : script 4 (record true b)=(1,record false b) := by
  cases b <;> decide +kernel

theorem initialized (b : Bool) (w : Word) :
    iterateSource CTS.next (cfg 0 (initial b++w)) 70=cfg 0 (w++record true b) := by
  rw [←sizeInitial b,process,startScript]

theorem replaced (b : Bool) (w : Word) :
    iterateSource CTS.next (cfg 4 (record true b++w)) 18=cfg 1 (w++record false b) := by
  rw [←sizeRecord true b,process,secondScript]

variable (n : Nat) (a b : Bool)

theorem written : current n a b (stage n)=cfg 4 (extension n a++payload n true b) := by
  rw [current,state,stage,plus,plus]
  change iterateSource CTS.next (iterateSource CTS.next
    (iterateSource CTS.next (cfg 0 (input n a b)) 70) (7*n)) 4=_
  rw [input,stem,List.append_assoc,List.append_assoc,initialized,List.append_assoc,
    Flag.consume _ _ _ Flag.newCell,List.append_assoc,List.append_assoc,Flag.padded,
    payload,data]

theorem rewrite :
    current n false b (stage n+18)=cfg 1 (data n++record false b) := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n false b (stage n)) 18=_
  rw [written,show extension n false=[] from rfl,List.nil_append,payload,replaced]

theorem progress (j : Nat) (l : j≤n) :
    current n false b (stage n+18+7*j)=cfg 1 (data (n-j)++record false b++data j) := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n false b (stage n+18)) _=_
  rw [rewrite,Flag.splitData n j l,List.append_assoc]
  exact Flag.consume 1 cell cell Flag.copied j _

theorem generated : current n a b (count n)=cfg 1 (payload n a b) := by
  cases a with
  | false =>
    rw [count,pass,←Nat.add_assoc,progress _ _ _ (Nat.le_refl _),Nat.sub_self];rfl
  | true =>
    rw [count,current,state,plus]
    change iterateSource CTS.next (current n true b (stage n)) _=_
    rw [written,extension,extra,Flag.pass,plus,
      show Flag.extension (n+2) true=Flag.jump++rep blank (n+2) from rfl,
      List.append_assoc,Flag.extensionStep,
      Flag.consume 1 blank [] (by simpa using Flag.skipped),Flag.erasedRep,List.append_nil]

theorem tapPair :
    ∃v,current n a b (count n)=cfg 1 (a::b::v) := by
  obtain ⟨v,e⟩ := generatedPair n a b
  exact ⟨v,by rw [generated,e]⟩

end Rule30.Copper.Fuse
