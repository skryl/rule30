import Rule30.HiddenTileHollyFourStationExample

/-! On all eight stationary codes, repeated N is exactly a bounded
cyclic tag step. Read four complemented slots and discard trailing ones.
The phase is determined by the remaining length. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station.Tag
open Ivy.Fifo (Word)

def program : CTS.Program := ⟨3,by decide,fun j =>
  if j.val=0 then [true,true,false] else []⟩

def trim (w : Word) := (w.reverse.dropWhile id).reverse
def meaning (v : Nibble) := trim [!Ring.a v,!Ring.b v,!Ring.c v,!Ring.d v]
def tape (i : Value) := meaning (items i)
def phase (w : Word) : Fin program.size := ⟨(5-w.length)%3,Nat.mod_lt _ (by decide)⟩
def source (i : Value) : CTS.Config program := ⟨phase (tape i),tape i⟩
def read (x : Row) (k : Nat) :=
  trim [!head x k,!secondSlot x k,!thirdSlot x k,!lastSlot x k]
def Rel (c : CTS.Config program) (x : Row) :=
  ∃i n,Ready x repeatN n i ∧ c=source i

variable {x : Row} {i : Value} {n : Nat} {c : CTS.Config program}

theorem code (i j : Value) :
    (tape i=tape j ↔ i=j) ∧ (tape i=[] ↔ i=4) ∧ (tape i).length≤4 := by
  decide +revert +kernel

theorem step (i : Value) : CTS.next (source i)=source (next false i) := by
  have h : (CTS.next (source i)).tape=tape (next false i) ∧
      (CTS.next (source i)).phase=(source (next false i)).phase := by
    decide +revert +kernel
  generalize a : CTS.next (source i)=z at *
  cases z with
  | mk p t =>
    change t=_ ∧ p=_ at h
    rw [h.1,h.2]
    rfl

theorem runStep (n k : Nat) (i : Value) :
    iterateSource CTS.next (source i) k=source (state (maps repeatN) n i k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a (u : CTS.Config program) (r : Nat) :
        iterateSource CTS.next u (r+1)=CTS.next (iterateSource CTS.next u r) := by
      induction r generalizing u with
      | zero => rfl
      | succ r ar => exact ar (CTS.next u)
    rw [a,ih,step,state]
    rfl

theorem actual (g : Ready x repeatN n i) (k : Nat) :
    read x k=(iterateSource CTS.next (source i) k).tape := by
  obtain ⟨a,b,d,e⟩ := g.slots k
  rw [read,a,b,d,e,runStep n]
  rfl

theorem empty (g : Ready x repeatN n i) (k : Nat) :
    read x k=[] ↔ state (maps repeatN) n i k=4 := by
  rw [actual g k,runStep n]
  exact (code _ i).2.1

theorem reports (g : Ready x repeatN n i) (t : Nat) :
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ read x k=[]) ∧
    (found x t ↔ ∃k,t=anchor k ∧ read x k=[]) := by
  simp only [g.spatial,g.vertical,empty g,true_and]

theorem pulse (g : Ready x repeatN n i) (k : Nat) :
    run x (mark k) sensor=decide (read x k≠[]) := by
  simp only [g.pulse,ne_eq,empty g]

def simulation : Simulation (@CTS.next program) (@CTS.halted program) detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨i,n,g,rfl⟩ h
    refine ⟨anchor 0,(g.spatial _).mpr ⟨0,rfl,?_⟩⟩
    exact (code i i).2.1.mp h
  advance := by
    rintro _ _ ⟨i,n,g,rfl⟩ h
    refine ⟨period,by decide,⟨next false i,n+1,g.advance,step i⟩,?_⟩
    intro t l w
    obtain ⟨r,q,z⟩ := (g.spatial _).mp w
    have a : r=0 := by unfold anchor period at *;omega
    rw [a,state] at z
    exact h ((code i i).2.1.mpr z)

theorem installation : ∃e : Encoding,∀i,
    let x := e.row (Queue.tape i)
    simulation.Rel (source i) x ∧
    (∀k,read x k=(iterateSource CTS.next (source i) k).tape) ∧
    (Halts CTS.next CTS.halted (source i) ↔ detector.eventually x) := by
  obtain ⟨e,w⟩ := commonEncoding
  refine ⟨e,fun i => ?_⟩
  have a : simulation.Rel (source i) (e.row (Queue.tape i)) := ⟨i,0,w i,rfl⟩
  exact ⟨a,actual (w i),simulation.correct a⟩

end Rule30.HiddenTile.Holly.Home.Four.Station.Tag
