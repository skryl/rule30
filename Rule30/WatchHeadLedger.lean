import Rule30.WatchHeadLogic
import Rule30.Quad.Suffix
import Rule30.CompassArchive

/-!
The script has a whole-row invariant, an exact growing word and an
external inverse. The inverse identifies what is preserved. It is
not an autonomous physical read of old records.
-/
namespace Rule30.HeadDispatch
open Plan.Packed (pack pack_bit)
open Quad.Compact (Suffix)
open Rotor.Front (evolve)
open Rotor.Front.Pair.Compass.Port.Wake.Archive (restore restore_eq top_run)
open Watched (Top)

private theorem same (a t : Nat) : Packet.evolve a t=evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [Packet.evolve,ih,evolve];rfl

private theorem top {a : Nat} (p : a≠0) : Top a a.log2 := by
  have q : a / 2^a.log2=1 := Nat.div_eq_of_lt_le
    (by rw [Nat.one_mul];exact Nat.log2_self_le p)
    (by rw [Nat.mul_comm,←Nat.pow_succ];exact Nat.lt_log2_self)
  exact ⟨by rw [Nat.testBit_to_div_mod,q];rfl,Watched.short a⟩

/-- An external decoder, parameterized by record age. -/
def read (age word : Nat) := restore (5*age) (word >>> (6*age))

namespace Input
variable (p : Input)

def source := pack (fun i => p.row (p.start+↑i)) (2*p.ticks+5+p.extra.log2)

def word : Nat → Nat
  | 0 => evolve p.source p.ticks
  | n+1 => turn (word n)

/-- The view from the moving register on round n. -/
def view (n : Nat) := run p.row (p.ticks+5*n)

theorem loaded : Suffix p.row p.start p.source := by
  intro i
  by_cases k : i<2*p.ticks+5+p.extra.log2
  · simp [source,pack_bit,k]
  simp [source,pack_bit,k,p.right (p.start+↑i) (by unfold start target;omega)]

theorem nonzero : p.source≠0 := by
  have h := p.loaded (2*p.ticks+3)
  rw [show p.start+↑(2*p.ticks+3:Nat)=p.target+3 by unfold start target;omega,
    p.data.2.2.2.2] at h
  intro e
  simp [e] at h

theorem whole (n : Nat) : Ready (p.view n) (-↑n) ∧ Suffix (p.view n) (-↑n) (p.word n) := by
  have ready (n : Nat) : Ready (p.view n) (-↑n) := by
    intro i
    rw [view,run_add,
      show -↑n-1-↑i=0-6*↑n-1-↑i+↑(5*n:Nat) by omega]
    exact p.ready.forever n i
  refine ⟨ready n,?_⟩
  induction n with
  | zero =>
    have a := p.loaded.after p.ticks
    rw [same,show p.start+↑p.ticks=0 by unfold start;omega] at a
    simpa [view,word] using a
  | succ n ih =>
    rw [←show -↑n-6+↑(6:Nat)= -↑n by omega] at ih
    have b := (ih.prepend (ready n).header).after 5
    rw [view,←run_add,Nat.add_assoc,
      show -↑n-6+↑(5:Nat)= -↑(n+1:Nat) by omega] at b
    rw [view,word,Nat.mul_succ]
    exact b

theorem suffix (n age : Nat) :
    p.word (n+age) >>> (6*age)=evolve (p.word n) (5*age) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,(p.whole _).2,←same,((p.whole _).2.after _),
    view,view,←run_add,show p.ticks+5*(n+age)=p.ticks+5*n+5*age by omega]
  congr 1
  omega

/-- A suffix of the later word encodes every bit of an earlier one,
including any alternate operands which the local gate did not select. -/
theorem recover (n age : Nat) : read age (p.word (n+age))=p.word n := by
  rw [read,p.suffix,restore_eq]

theorem original (n : Nat) :
    restore p.ticks (read n (p.word n))=p.source := by
  have a := p.recover 0 n
  rw [Nat.zero_add] at a
  rw [a,word,restore_eq]

theorem grows (n : Nat) : Top (p.word n) (p.source.log2+6*n) := by
  have q := top_run (top_run (top p.nonzero) p.ticks) (5*n)
  have e := p.suffix 0 n
  rw [Nat.zero_add,word] at e
  rw [←e] at q
  constructor
  · have k := q.1
    rw [Nat.testBit_shiftRight,Nat.add_comm] at k
    exact k
  intro i hi
  have k := q.2 (i-6*n) (by omega)
  rwa [Nat.testBit_shiftRight,show 6*n+(i-6*n)=i by omega] at k

/-- Beyond the first two rounds a NAND writes the new low bit.
The high part evolves independently and carries the complete past. -/
theorem loop (n : Nat) (late : 2≤n) :
    (p.word n).testBit 1=(!(p.word n).testBit 0) ∧
    (p.word (n+1)).testBit 0=(!((p.word n).testBit 0 && (p.word n).testBit 2)) ∧
    p.word (n+1) >>> 6=evolve (p.word n) 5 := by
  refine ⟨?_,?_,p.suffix n 1⟩
  · rw [(p.whole _).2,(p.whole _).2,Int.natCast_one,Int.natCast_zero,Int.add_zero]
    exact (p.branch n late).1
  rw [(p.whole _).2,(p.whole _).2,(p.whole _).2,Int.natCast_zero,Int.add_zero,Int.add_zero,
    show -↑(n+1:Nat)= -↑n-1 by omega]
  exact (p.branch n late).2

end Input
end Rule30.HeadDispatch
