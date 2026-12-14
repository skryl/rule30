import Rule30.WatchDuetLiteral

/-!
An infinite cyclic program can also take its two input bits at
independent literal sites. The bound on the period is uniform in
those bits and in the arbitrary extra suffix.
-/
namespace Rule30.Watched.Control.Motion.Duet

open FeedRail
open Diagonal.Packets.Spatial

def continuous (fs : List Map) (i : State) (z : Nat) :=
  start init (Loop.loop (text fs)) (literal i z)

theorem begins (fs : List Map) (i : State) (z : Nat) :
    let x := continuous fs i z
    x 62=first i ∧ x 85=second i ∧
    run x 150=forever fs (result init (literal i z)) := by
  have a := journey (prime i z).1 (Loop.loop (text fs))
  rw [init_size.2] at a
  refine ⟨?_,?_,a⟩
  · change continuous fs i z 62=_
    rw [continuous,start,shift,init_size.1]
    exact (operands i z).1
  change continuous fs i z 85=_
  rw [continuous,start,shift,init_size.1]
  exact (operands i z).2

variable {fs : List Map}

theorem recurring (pos : 0<travel fs) (i : State) (z n : Nat) :
    let y := run (continuous fs i z) (150+rounds fs n)
    y (4-↑(offset fs n))=first (state fs i n) ∧
    y (36-↑(offset fs n))=second (state fs i n) := by
  dsimp only
  rw [run_add,(begins _ _ _).2.2]
  exact cells pos (prime i z).2 _

private theorem brick (pos : 0<travel fs) (i : State) (z : Nat) :
    Repeats (continuous fs i z) (-↑(150+duration fs+travel fs:Nat))
      (2^(2*(150+duration fs))) := by
  have le := (lengths fs).2.1
  apply Determined.repeats
  apply determines (s:=150) (d:=duration fs+travel fs) (by omega) (by omega)
  intro j hj
  have a := Loop.returns pos (run_ok (prime i z).2 fs).1 (j+150)
    (by change j+150 ≤ -↑(duration fs+travel fs:Nat);omega)
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,run_add,
    (begins _ _ _).2.2]
  simp only [Diagonal.Packets.Ground.right,run,Int.natCast_zero,Int.add_zero] at a
  rw [show j+↑(150+duration fs:Nat)=j+150+↑(time (text fs)) by unfold duration;omega,
    show j+↑(duration fs+travel fs:Nat)+↑(150:Nat)=j+150+↑(Loop.margin (text fs)) by
      unfold Loop.margin duration travel;omega]
  exact a

theorem tails (pos : 0<travel fs) :
    ∃ s p : Nat, 0<p ∧ s+p≤150+duration fs+travel fs+2^(2*(150+duration fs)) ∧
      ∀ i z,
        (∀ j : Int, j≤ -↑s →
          continuous fs i z (j-↑p)=continuous fs i z j ∧
          continuous fs i z j=continuous fs 0 0 j) ∧
        (∀ j : Int, 61+↑(literal i z).log2<j → continuous fs i z j=false) := by
  obtain ⟨a,p,h,b,m⟩ := brick pos 0 0
  refine ⟨150+duration fs+travel fs+a,p,h,by omega,?_⟩
  intro i z
  have l (j : Int) (hj : j≤0) : continuous fs i z j=continuous fs 0 0 j := by
    rw [continuous,continuous,start,start,shift,shift,build,build,
      if_pos (by omega),if_pos (by omega)]
  constructor
  · intro j hj
    rw [l j (by omega),l (j-↑p) (by omega)]
    exact ⟨m j (by omega),rfl⟩
  intro j hj
  rw [continuous,start,shift,init_size.1,build,if_neg (by omega),short _ _ (by omega)]

end Rule30.Watched.Control.Motion.Duet
