import Rule30.ForwardLoomTrioLatch

/-! Only genuine commands constrain the wire. Since the three
highs finish strictly before the tape empties, arbitrary later
samples cannot change the first trigger. -/
namespace Rule30.ForwardLoom.Trio
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Track (boundary High Triple Approaches)
open Track.Shape (table)
open Spur (Bits)
set_option Elab.async false

def tape (P w : Word) := line (table P) (Weave.input w)

structure Clock (P w : Word) (b : Bits) : Prop where
  payload : 0<P.length
  approaches : Approaches P w
  faithful : ∀k,tape P w k≠[] → b k=raw P w k

variable {P w : Word} {b : Bits} {k : Nat}

theorem high (P w : Word) (k : Nat) : raw P w k=true ↔ High (boundary P w) k := by
  change (tape P w k).headD false=true ↔ (tape P w k).head?=some true
  cases tape P w k <;> simp

theorem three (P w : Word) (k : Nat) : triple (raw P w) k ↔ Triple (boundary P w) k := by
  simp only [triple,Triple,high]

theorem previous (e : tape P w k≠[]) {j : Nat} (l : j≤k) : tape P w j≠[] := by
  intro u
  apply e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (congrArg CTS.Config.tape (Spur.empty_fixed (p:=table P) (w:=Weave.input w)
    (k:=j) u m)).trans u

theorem alive {j : Nat} (h : raw P w j=true) : tape P w j≠[] := by
  change (tape P w j).headD false=true at h
  intro e
  rw [e] at h
  contradiction

namespace Clock
variable (c : Clock P w b)
include c

theorem before (e : tape P w k=[]) : seen (raw P w) k := by
  obtain ⟨i,g⟩ := (c.approaches.signal c.payload).mpr ⟨k,e⟩
  have z := (three _ _ i).mpr g
  exact ⟨i,Nat.lt_of_not_ge (fun l => previous (alive z.2.2) l e),z⟩

theorem agree (k : Nat) : read b k=read (raw P w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [read,read,ih]
    by_cases e : tape P w k=[]
    · rw [(matched (spaced c.payload w) k).mpr (c.before e),absorbs,absorbs]
    rw [c.faithful k e]

theorem events (k : Nat) : seen b k ↔ seen (raw P w) k := by
  constructor
  · rintro ⟨i,d,l,m,h⟩
    by_cases g : tape P w k=[]
    · exact c.before g
    rw [c.faithful _ (previous g (by omega))] at l m h
    exact ⟨i,d,l,m,h⟩
  rintro ⟨i,d,l,m,h⟩
  refine ⟨i,d,?_,?_,?_⟩
  · exact (c.faithful _ (alive l)).trans l
  · exact (c.faithful _ (alive m)).trans m
  exact (c.faithful _ (alive h)).trans h

theorem exact (k : Nat) : read b k=none ↔ seen b k := by
  rw [c.agree,matched (spaced c.payload w),c.events]

theorem first (k : Nat) : read b (k+1)=none ∧ read b k≠none ↔
    (∃i,k=i+20 ∧ triple b i) ∧ ¬seen b k := by
  rw [Ne,c.exact,c.exact,already]
  exact ⟨fun z => ⟨z.1.resolve_left z.2,z.2⟩,fun z => ⟨.inr z.1,z.2⟩⟩

theorem iff : (∃k,read b k=none) ↔ Halts CTS.next CTS.halted (boundary P w) := by
  simp only [c.agree]
  rw [occurrence (spaced c.payload w)]
  simp only [three]
  exact c.approaches.signal c.payload

theorem recognized : (∃i,triple b i) ↔ Halts CTS.next CTS.halted (boundary P w) := by
  rw [←c.iff]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i+21,(c.exact _).mpr ⟨i,by omega,h⟩⟩
  rintro ⟨k,h⟩
  obtain ⟨i,_,v⟩ := (c.exact _).mp h
  exact ⟨i,v⟩

end Clock

theorem on_source (hp : 0<P.length) (a : Approaches P w) : Clock P w (raw P w) :=
  ⟨hp,a,fun _ _ => rfl⟩

end Rule30.ForwardLoom.Trio
