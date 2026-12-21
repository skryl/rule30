import Rule30.BobbinLogicReturnCyclerTwinMoves

/-! Unbounded first-hit observation on the unmodified binary source,
conditional on a finite collection of passing live frames.
The optional loader keeps every initial program word independent
of both stack contents and of the initial head symbol. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {σ : Type} {p : Table σ} {u : Program σ} {c : Config σ} {w : Word} {offset : Nat}

def flagged (u : Program σ) (w : Word) (offset n : Nat) :=
  ∃j≤n, (line source w (stamp w (offset+u.period*j+1)))[2]?=some true

theorem binary (a : passes p u)
    (e : Ready p u c (turns (scan 0 w) offset)) (n : Nat) :
    flagged u w offset n ↔ HaltsBy p c n := by
  rw [←recognizes a e n]
  simp only [flagged,detected,stamp,produced,Fifo.exact,turns.add]

def install (p : Table σ) (u : Program σ) (c : Config σ) :=
  Energy.literal 4 ((if (p c.state c.head).isSome then 2 else 1)::memory u c)

theorem opened (p : Table σ) (u : Program σ) (c : Config σ) :
    Ready p u c (scan 0 (install p u c)) := by
  rw [install,Energy.install]
  unfold Ready Outcome
  cases (p c.state c.head).isSome with
  | false => exact ⟨fun e => (nomatch e),fun _ => ⟨_,rfl⟩⟩
  | true => exact ⟨fun _ => ⟨_,rfl,Calls.Ages.Fold.Same.refl _⟩,fun e => (nomatch e)⟩

theorem unbounded (a : passes p u) (c : Config σ) (n : Nat) :
    flagged u (install p u c) 0 n ↔ HaltsBy p c n :=
  binary a (opened p u c) n

structure Loader where
  duration : Nat
  start : Frame

def prepared (p : Table σ) (u : Program σ) (s : σ) (l : Loader) :=
  ∀ b : Bool, passage l.duration (p s b).isSome
    (adjust l.start 1 0 u.radix (cell b)) (u.layout s b)

instance (p : Table σ) (u : Program σ) (s : σ) (l : Loader) :
    Decidable (prepared p u s l) := by unfold prepared;infer_instance

def load (u : Program σ) (l : Loader) (b : Bool) (west east : List Bool) :=
  Energy.literal 4 ([2]++word l.start (number u.radix west) (number u.radix (b::east)))

theorem shared {l : Loader} {s : σ} (a : passes p u) (q : prepared p u s l)
    (b : Bool) (west east : List Bool) (n : Nat) :
    flagged u (load u l b west east) l.duration n ↔ HaltsBy p ⟨s,b,west,east⟩ n := by
  apply binary a
  rw [load,Energy.install]
  apply arrives (x:=number u.radix west) (y:=number u.radix east) (q b)
  rw [adjusted,Nat.one_mul,Nat.add_zero,number]
  exact Calls.Ages.Fold.Same.refl _

theorem eventually (a : passes p u) (c : Config σ) :
    (∃j, (line source (install p u c)
      (stamp (install p u c) (u.period*j+1)))[2]?=some true) ↔ ∃n, HaltsBy p c n := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,(unbounded a c j).mp ⟨j,Nat.le_refl j,by rw [Nat.zero_add];exact h⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨j,_,v⟩ := (unbounded a c n).mpr h
    exact ⟨j,by rw [Nat.zero_add] at v;exact v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
