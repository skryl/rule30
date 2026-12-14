import Rule30.ForwardPaceCost

/-!
An adaptive single-site reader of the original Queue. Its physical
motion is rightward by one cell or stationary, the latter only at
a block change. It reads the program first. Each subsequent block
uses at most three raw samples and never returns to an earlier ray.

The reader is external. Its growing phase numbers and arithmetic
remain part of the procedure, including the deferred append offset.
-/
namespace Rule30.ForwardPace
open ForwardSlice (depth start)
open Rotor.Front.Pair.Compass
open Queue (code panel data stop)
open Pulse (Word)
open CTS (Program next)
open ForwardQueue (goal)

theorem total (p : Program) (w : Word) (m : Option Nat) (n : Nat) :
    let d := (data p).length
    let j := 3*n+2
    let L := depth p j-d
    let f := literal ((code p).row w) (stop p)
    let r := ForwardSlice.load p.size d (prep d f)
    initial d+cost r f m (.waiting start) (d+1) (initial d) L ≤
      initial d+L*((panel p).P*2^(j+2)) := by
  have g := current p w
  have a := (ForwardSlice.boundary p (3*n+2)).1
  have b := (ForwardSlice.boundary p (start.head+1)).1
  unfold ForwardSlice.edge at a b
  dsimp only
  rw [loaded g,←ForwardSlice.period p]
  exact Nat.add_le_add_left (bound (s:=.waiting start) (k:=(data p).length+1) g m (3*n+2) (initial (data p).length) (depth p (3*n+2)-(data p).length) (Nat.le_of_lt b) (by simp [level,start])
    (by omega)) _

theorem observedGoal (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (CTS.initial p w) ↔
      ∃ n, alarm p.size (data p).length ((code p).row w) m n=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(byDepth p w m n).mpr ⟨n,Nat.le_refl _,h⟩⟩
  rintro ⟨n,h⟩
  obtain ⟨k,_,v⟩ := (checked p w m n).mp h
  exact ⟨k,v⟩

theorem empty (p : Program) (w : Word) :
    Halts next CTS.halted (CTS.initial p w) ↔
      ∃ n, alarm p.size (data p).length ((code p).row w) none n=true :=
  observedGoal p w none

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (CTS.initial p.prog w) ↔
      ∃ n, alarm p.prog.size (data p.prog).length
        ((code p.prog).row w) (some p.mark.val) n=true := by
  rw [←observedGoal]
  simp [Halts,goal,Plan.Target.marked,Fin.ext_iff]

end Rule30.ForwardPace
