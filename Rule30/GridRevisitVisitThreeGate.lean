import Rule30.GridRevisitVisitThreePeriod

/-!
Three independently addressable raw bits, with one zero between each pair. The same five cells contain the incremented value five ticks after the start. All eight low fields have the same earlier 33 cells.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Three
open Dispatch

def code (k : Nat) := k%2+4*(k/2%2)+16*(k/4%2)
def word (k : Nat) := 0x1ac724e21+(code k <<< 33)
def nextWord (k : Nat) := 0x5426559d+(code (k+1) <<< 33)
def start (m : Nat) := 94064+98304*m
def launch (u : Nat) := Dispatch.stock (8192*u)

theorem modCode (k : Nat) : code (k%8)=code k := by unfold code;omega
theorem modWord (k : Nat) : word (k%8)=word k := by rw [word,modCode];rfl

def snapshot (k j : Nat) :=
  Repeat.manyBits (idle j) (Repeat.manyBits (stack (if j=8 then 30 else 31))
    (entry (122+128*k)))

private theorem check (k : Fin 8) :
    snapshot k 8%2^38=word k ∧ snapshot k 1%2^38=nextWord k := by
  revert k
  decide +kernel

theorem entryMod (k : Nat) : entry (122+128*k)=entry (122+128*(k%8)) := by
  have u : highPage (122+128*k)=highPage (122+128*(k%8)) := by
    apply Bool.eq_iff_iff.mpr;simp [highPage];omega
  have v : laneIndex (122+128*k)=laneIndex (122+128*(k%8)) := by
    apply Fin.ext;unfold laneIndex Dispatch.index;simp only;omega
  rw [entry,entry,u,v]

theorem snapshot_ok (u m j : Nat) (l : j=8 ∨ j=1) :
    Block38 (strip (8192*u) (start m+(if j=8 then 0 else 5))) (snapshot (u+m) j%2^38) := by
  intro r h
  let z := 122+128*(u+m)
  have f := fillLocalMany (register z) (stack (if j=8 then 30 else 31))
  rw [add,Repeat.many_ok] at f
  have e := fillLocalMany f (idle j) r h
  rw [Repeat.many_ok] at e
  rw [Dispatch.instant,show (start m+(if j=8 then 0 else 5))%12=j by
    rcases l with rfl|rfl <;> simp [start] <;> omega,
    show 8192*u+(start m+(if j=8 then 0 else 5))/12=64*z+(if j=8 then 30 else 31) by
      rcases l with rfl|rfl <;> simp [start,z] <;> omega,
    Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
  exact e

theorem snapshotMod (k j : Nat) : snapshot k j=snapshot (k%8) j := by
  rw [snapshot,snapshot,entryMod]

theorem atStart (u m : Nat) :
    Block38 (strip (8192*u) (start m)) (word (u+m)) := by
  have z := snapshot_ok u m 8 (Or.inl rfl)
  have f := (check ⟨(u+m)%8,by omega⟩).1
  change snapshot ((u+m)%8) 8%2^38=word ((u+m)%8) at f
  rw [snapshotMod,f,modWord] at z
  exact z

theorem atFive (u m : Nat) :
    Block38 (strip (8192*u) (start m+5)) (nextWord (u+m)) := by
  have z := snapshot_ok u m 1 (Or.inr rfl)
  have f := (check ⟨(u+m)%8,by omega⟩).2
  change snapshot ((u+m)%8) 1%2^38=nextWord ((u+m)%8) at f
  rw [snapshotMod,f] at z
  have e : code ((u+m)%8+1)=code (u+m+1) := by unfold code;omega
  rw [nextWord,e] at z
  exact z

end Three

end Rule30.Grid.Revisit.Visit
