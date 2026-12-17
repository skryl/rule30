import Rule30.TrackCrossedLayout

/-! Every generation up to the independent reads survives relocation,
with the same two one-hot sites per input letter and no duplicate. -/
namespace Rule30.TrackCrossed
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (clock phase pulse view)
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def readings (x : Row) (i k : Nat) :=
  (List.range 12).map fun r => TrackFork.observe x (location i r) (TrackFork.date 0 k)
def scan (x : Row) (n k : Nat) := TrackBrake.fuse (fun i => TrackFork.pack (readings x i k)) n
def inlet (x : Row) (n : Nat) :=
  TrackBrake.fuse (fun i => (List.range 8).map fun r => x (location i (r+2))) n
def through (a : Bool) (k : Nat) :=
  if k≤2 then TrackFork.single a (phase k)
  else if k=3 then TrackFork.write a true else TrackFork.result a true true

theorem unmoved (a b : Bool) (k : Fin 5) :
    let u := TrackBrake.iterate (patch a b) (TrackFork.date 0 k.val)
    fields u 790=through a k.val ∧ fields u 1623=through b k.val := by
  decide +revert +kernel

theorem visits (w : Word) (k : Nat) (l : k≤4) :
    TrackFork.observe (row w) 790 (TrackFork.date 0 k)=through (atIndex w 2) k ∧
    TrackFork.observe (row w) 1623 (TrackFork.date 0 k)=through (atIndex w 6) k := by
  have g := move (base w) (TrackFork.date 0 k)
  have m := unmoved (atIndex w 2) (atIndex w 6) ⟨k,by omega⟩
  rw [TrackFork.bridge,TrackFork.bridge]
  exact ⟨(earlier g 790 (by decide)).trans m.1,(earlier g 1623 (by decide)).trans m.2⟩

variable {w : Word} {i r k : Nat} {a : Bool}

theorem main (g : w[i]?=some a) (v : i=2 ∨ i=6) (l : k≤4) :
    TrackFork.observe (TrackFork.board true 0 w) (TrackFork.point 0 i 3) (TrackFork.date 0 k)=
      through a k := by
  have c := TrackFork.slot (d:=0) (p:=true) (r:=3) g (by decide)
  rw [show TrackBrake.depth (0+1) i=1 by rcases v with rfl|rfl <;> rfl,
    show TrackBrake.raw a 3=a by cases a <;> rfl,
    show TrackFork.enable true 3=true by rfl,
    show TrackFork.gate 0 i=true by rcases v with rfl|rfl <;> rfl] at c
  by_cases h : k≤2
  · rw [through,if_pos h,TrackFork.date,if_pos (by omega),c.early (by omega),
      pulse,decide_eq_true (by omega),Bool.and_true]
  rcases show k=3 ∨ k=4 by omega with rfl|rfl
  · simpa [through,TrackFork.date] using c.final.1
  simpa [through,TrackFork.date] using c.final.2

theorem identical (g : w[i]?=some a) (u : r<12) (l : k≤4) :
    TrackFork.observe (row w) (location i r) (TrackFork.date 0 k)=
    TrackFork.observe (TrackFork.board true 0 w) (TrackFork.point 0 i r) (TrackFork.date 0 k) := by
  by_cases h : 12*i+r=27
  · obtain ⟨rfl,rfl⟩ : i=2 ∧ r=3 := by omega
    rw [main g (by simp) l,show location 2 3=790 by rfl,(visits w k l).1,atIndex,g]
    rfl
  by_cases m : 12*i+r=75
  · obtain ⟨rfl,rfl⟩ : i=6 ∧ r=3 := by omega
    rw [main g (by simp) l,show location 6 3=1623 by rfl,(visits w k l).2,atIndex,g]
    rfl
  have a₀ := other g u h m
  have a₁ := TrackFork.slot (d:=0) (p:=true) g u
  have e : TrackFork.date 0 k≤TrackBrake.stop (0+1) := by
    unfold TrackFork.date TrackBrake.stop clock
    split <;> omega
  exact (a₀.lift e).trans (a₁.lift e).symm

theorem same (w : Word) (k : Nat) (l : k≤4) :
    scan (row w) w.length k=
      TrackFork.scan (TrackFork.board true 0 w) 0 w.length (TrackFork.date 0 k) := by
  have e (n : Nat) (h : n≤w.length) :
      scan (row w) n k=
        TrackFork.scan (TrackFork.board true 0 w) 0 n (TrackFork.date 0 k) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have q : readings (row w) n k=
          TrackFork.panel (TrackFork.board true 0 w) 0 (TrackFork.date 0 k) n := by
        apply List.map_congr_left
        intro r u
        exact identical (List.getElem?_eq_getElem (by omega)) (List.mem_range.mp u) l
      have S := congr (congrArg List.append (ih (by omega))) (congrArg TrackFork.pack q)
      exact S
  exact e _ (Nat.le_refl _)

theorem early (w : Word) (o : w.length%2=1) :
    let p := TrackFork.program true
    let s := TrackKiln.source p w
    inlet (row w) w.length=s.tape ∧
    ∀ k,k≤4 → scan (row w) w.length k=(Code.epoch s k).tape := by
  refine ⟨?_,?_⟩
  · apply TrackBrake.direct (g:=Weave.letter)
    intro i a v
    rw [show Weave.letter a=_ from (TrackBrake.base a).1.symm]
    apply List.map_congr_left
    intro r l
    exact input v (by simp only [List.mem_range] at l;omega)
  intro j l
  rw [same _ _ l]
  exact (TrackFork.generations (d:=0) (m:=w.length) true (by simp) o).2 _ l

end Rule30.TrackCrossed
