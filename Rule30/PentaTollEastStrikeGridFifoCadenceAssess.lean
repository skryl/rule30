import Rule30.PentaTollEastStrikeGridFifoCadenceReissue

/-! Finite evaluation once an upper bound on the initial plain region
has been certified. All address calculations and head measurements use
the literal board. Only physically present samples may authorize a
positive result. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def test (c : Settings) (v : Word) := (List.range v.length).any (check c v)

def assess (cut m : Nat) (v : Word) :=
  present cut v (input cut m) (amount m) &&
    ((List.range (v.length+1)).any fun k =>
      present cut v (history cut m) k &&
      test (configure cut m v) (restore cut v (history cut m) k))

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem positive (k : Nat)
    (b : test (settings (fixedBoard p s)) (clip (trace (fixedBoard p s).x) k)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨i,_,e⟩ := List.any_eq_true.mp b
  exact Quarter.sound _ (Track.Latch.Fixed.correct p s)
    ((accepts _ _).mp (valid _ _ _ i e))

theorem possible (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,test (settings (fixedBoard p s)) (clip (trace (fixedBoard p s).x) k)=true := by
  obtain ⟨i,_,b⟩ := (Quarter.detection (fixedBoard p s) (Track.Latch.Fixed.correct p s) 0).mpr h
  obtain ⟨k,z⟩ := complete _ _ _ ((accepts _ i).mpr b)
  obtain ⟨q,e⟩ := z k (Nat.le_refl _)
  refine ⟨k,List.any_eq_true.mpr ⟨i,List.mem_range.mpr ?_,e⟩⟩
  rwa [clipLength]

theorem correct (cut m t : Nat) (h : Entry.border p s≤m)
    (b : assess cut m (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  rw [assess,Bool.and_eq_true,List.any_eq_true] at b
  obtain ⟨l,k,_,g⟩ := b
  obtain ⟨u,e⟩ := Bool.and_eq_true _ _ |>.mp g
  rw [tape p s cut m t h l,past p s cut m t k h u] at e
  exact positive p s k e

theorem sufficient (cut m : Nat) (h : Entry.border p s≤m) (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃u,∀t,u≤t → assess cut m (segment (recording p s) cut t)=true := by
  obtain ⟨k,b⟩ := possible p s g
  obtain ⟨d,l⟩ := available cut (recording p s) (input cut m) (amount m)
  obtain ⟨v,z⟩ := available cut (recording p s) (history cut m) k
  refine ⟨k+d+v,?_⟩
  intro t r
  have e := l t (by omega)
  have f := z t (by omega)
  rw [assess,Bool.and_eq_true,List.any_eq_true]
  refine ⟨e,k,List.mem_range.mpr (by rw [segmentLength];omega),?_⟩
  rw [Bool.and_eq_true,tape p s cut m t h e,past p s cut m t k h f]
  exact ⟨f,b⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
