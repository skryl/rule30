import Rule30.CompassBellCrestGridSeriesRead

/-!
A finite patch of a single periodic background, containing one
threshold defect and one defect per armed source stage, with a
final fixed sentinel. The width depends only on the common height.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port top getH operands increasing)
open Compass.Pulse (Word)

def extent (h : Nat) := 533*(port h (Bell.Crest.Scan.Split.Grid.Series.top h)+1)
def readFirst (w : Word) := port (getH w) (Bell.Crest.Scan.Split.Grid.rightCount
  (Bell.Crest.Scan.Split.Grid.Series.sample (getH w) w))
def readSites (w : Word) := operands (getH w) (2^getH w) w
def raw (w : Word) := ridge (readFirst w) (readSites w)
def code : Encoding where
  left := wall
  right := east
  start _ := 1
  data w := List.ofFn (fun i : Fin (extent (getH w)) => raw w (1+↑i.val))

theorem parsed (a : Bank) : raw a.seed=layout a := by
  have z : readSites a.seed=sites a := by
    rw [readSites,a.readHeight,←a.stageCount]
    exact Bell.Crest.Scan.Split.Grid.Series.parse a.uniformStages
  rw [raw,z,readFirst,a.readHeight,a.readBound];rfl

theorem outside (a : Bank) (i : Int) (p : i≤0 ∨ ↑(extent a.h)<i) : layout a i=base i := by
  obtain ⟨l,r,q⟩ := offsets .gt
  unfold extent at p
  rw [layout,ridge,if_neg]
  rintro (e|e)
  · have g : first a≤port a.h (Bell.Crest.Scan.Split.Grid.Series.top a.h) := increasing _ a.bound
    unfold firstPort origin at e;omega
  obtain ⟨v,f,g⟩ := List.mem_map.mp e
  obtain ⟨u,s,rfl⟩ := List.mem_map.mp f
  have y := u.left
  rw [a.uniformStages u s] at y
  have b := increasing a.h (show u.m≤Bell.Crest.Scan.Split.Grid.Series.top a.h by unfold Bell.Crest.Scan.Split.Grid.Series.top;omega)
  unfold secondPort origin at g
  omega

theorem installed (a : Bank) : code.row a.seed=layout a := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,parsed,a.readHeight]
  by_cases e : i<1
  · rw [if_pos e,wall_read,outside _ i (Or.inl (by omega)),
      show i=origin 0-↑(1-i-1).toNat by unfold origin;omega]
    rw [intact];congr 1;unfold origin;omega
  rw [if_neg e]
  split
  · congr 1;omega
  rename_i q
  rw [read,outside _ i (Or.inr (by omega)),base]
  apply congrArg (Nat.testBit slab)
  unfold extent at q ⊢;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
