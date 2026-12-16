import Rule30.CopperGuardAtlasSimulation

/-!
A finite word suffices to supply a complete table. Only its
2^n entries matter at arity n. The layout does not need a
semantic predicate or an oracle for the actual input.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

def entriesOf (f : Word → Bool) (n : Nat) : Word :=
  List.ofFn fun i : Fin (2^n) => f (decode n i.val)
def value (bits : Word) (x : Word) := (bits[(votes x).count true]?).getD false
def install (bits : Word) := encoding (value bits)

theorem lookupValue (f : Word → Bool) (x : Word) :
    value (entriesOf f x.length) x=f x := by
  have g : (votes x).count true<2^x.length :=
    Nat.lt_of_le_of_lt List.count_le_length (by rw [←voteCount];omega)
  rw [value,entriesOf,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact g),
    List.getElem_ofFn]
  change f (decode x.length ((votes x).count true))=_
  rw [decodeVotes]

theorem finite (bits x : Word) :
    let q := value bits
    simulation.Rel (CTS.initial (source P) (bootTape q x)) ((install bits).row x) ∧
    (Halts CTS.next CTS.halted (CTS.initial (source P) (bootTape q x)) ↔ q x=true) ∧
    (Watched.alarm.eventually ((install bits).row x) ↔ q x=true) ∧
    (q x=false → ∀t,¬Watched.alarm.fires (run ((install bits).row x) t)) :=
  ⟨begins _ _,accepts _ _,detector _ _,quiet _ _⟩

theorem supply (f : Word → Bool) (n : Nat) :
    ∃ bits : Word,bits.length=2^n ∧ ∀x : Word,x.length=n →
      (Watched.alarm.eventually ((install bits).row x) ↔ f x=true) := by
  refine ⟨entriesOf f n,List.length_ofFn,?_⟩
  intro x e
  subst n
  exact (finite _ x).2.2.1.trans (by rw [lookupValue])

theorem layout (f g : Word → Bool) (x y : Word) (e : x.length=y.length) :
    (raw f x).length=(raw g y).length ∧ (code f x).length=(code g y).length ∧
    index x=index y ∧ (board f x).due=(board g y).due := by
  have a : (votes x).length=(votes y).length := by
    have u := voteCount x
    have v := voteCount y
    rw [e] at u
    omega
  have z : index x=index y := by rw [index,index,shift,shift,e,a]
  refine ⟨by rw [uniformWidth,uniformWidth,e],by rw [physicalLength,physicalLength,e],z,?_⟩
  simp only [Board.due,Board.trigger,Board.land,Board.release,Board.flight,Board.half,
    Board.unit,Board.size,Board.scale,Board.rate,Board.socket,board,z]

end Rule30.Copper.GuardAtlas
