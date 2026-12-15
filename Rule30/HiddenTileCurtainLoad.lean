import Rule30.HiddenTileCurtainCross

/-!
One strict comparison followed by a prepared continuation.
Any count at or above the threshold opens the same handoff.
-/
namespace Rule30.HiddenTile.Curtain
open Restart (Belt Bar Bits Matches gap edge stripe under pause)

def plant (k : Nat) (w : Bits) (m : Nat) (y : Row) : Row := fun i =>
  if i<port k w.length then under clockPair 0 (time k w.length) (model m y) i
  else copy (size w.length) (pieces k w) i

def Ready (x : Row) (k : Nat) (w : Bits) (m : Nat) (y : Row) :=
  Matches x (plant k w m y) (size w.length)

def Quiet (y : Row) (m : Nat) :=
  ∀ x, Track x m → Matches (run x (gap m)) y m → ¬Warn x m (-170)

variable {x y : Row} {k m t : Nat} {w : Bits}

theorem quiet (k : Nat) (w : Bits) (m : Nat) (y : Row) :
    Quiet (plant k w m y) (size w.length) := by
  let p := copy (size w.length) (pieces k w)
  intro x a b hit
  have r := reached (size w.length) p
  have c := modeled (size w.length) p
  have d := (printed _ _).congr r
  rw [pieces,line,part,List.append_assoc] at d
  apply silent c d
  apply transfer a c _ hit
  intro i lo hi
  rw [b i hi,plant,if_neg (by unfold port time budget;omega),r i hi]

theorem Ready.high (a : Ready x k w m y) : Linked x k w := by
  let p := copy (size w.length) (pieces k w)
  let z := fun i => if i<port k w.length then p i else x i
  refine ⟨z,(printed _ _).congr ?_,?_⟩
  · intro i hi
    dsimp only [z]
    split
    · rfl
    rename_i h
    rw [a i hi,plant,if_neg h]
  intro i hi
  dsimp only [z]
  rw [if_neg (by omega)]

theorem Ready.enter (a : Ready x k w m y) (h : k≤w.count true) :
    ∀ i, i<0 → run x (time k w.length) i=model m y i := by
  have l : ∀ i : Int, i<0-↑(time k w.length) →
      run x 0 i=under clockPair 0 (time k w.length) (model m y) i := by
    intro i hi
    rw [run,a i (by unfold size;omega),plant,if_pos (by unfold port;omega)]
  have g := Restart.realized l (fun r hr => by
    rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
    exact a.high.shield h hr)
  rwa [Nat.zero_add] at g

theorem Ready.bar (a : Ready x k w m y) (h : k≤w.count true) :
    Bar x (time k w.length) (edge m) (-2) := by
  intro i lo hi
  rw [a.enter h i (by omega),model,if_neg (by omega)]
  rfl

theorem Ready.track (a : Ready x k w m y) (h : k≤w.count true) :
    Track (run x (time k w.length)) m := by
  have b := a.bar h
  exact belt ⟨fun i l r => b i l (by omega),
    fun i l r => b.move (by decide) 10 i l (by omega)⟩

theorem Ready.restart (a : Ready x k w m y) (h : k≤w.count true) :
    Matches (run x (time k w.length+gap m)) y m := by
  rw [run_add]
  apply arrived (a.track h)
  intro i hi
  rw [a.enter h i (by have := Restart.margins m;omega),model,if_pos hi]

theorem Ready.hold (a : Ready x k w m y) (h : k≤w.count true) (q : Quiet y m)
    (ht : t<time k w.length+gap m) : ¬detector.fires (run x t) := by
  by_cases e : t<time k w.length
  · exact a.high.before h e
  let u := t-time k w.length
  have f : t=time k w.length+u := by unfold u;omega
  have g := a.restart h
  rw [run_add] at g
  intro bad
  by_cases l : -5≤edge m+↑u
  · rw [f,run_add] at bad
    exact q _ (a.track h) g ⟨u,by omega,l,by unfold site;omega,bad⟩
  have z := a.bar h |>.move (by decide) u (-5) (by omega) (by decide)
  have r := narrow bad 7 (by decide)
  rw [Ruler.frame,show (-12:Int)-↑t+↑(7:Nat)+↑t= -5 by omega,f,z] at r
  exact Bool.false_ne_true r

end Rule30.HiddenTile.Curtain
