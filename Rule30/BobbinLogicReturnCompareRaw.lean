import Rule30.BobbinLogicReturnCompareControl
import Rule30.BobbinLogicTailMirrorRaw

/-! At equality the gated run and an independent binary program
meet exactly after the program's first complete sweep. Every
subsequent binary command agrees, including all zero padding. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Compare
open HiddenTile.Ivy.Fifo (Word line table tick)
open Tail.Mirror (Cycles Bounded order result)
set_option Elab.async false

def run (x y w : Word) := Tail.Mirror.input x y ++ extra y.length (scan 0 w)

def together (u v : Word) (i j : Nat) :=
  ∀n,phase (i+n)=phase (j+n) ∧ line source u (i+n)=line source v (j+n)

theorem meet {u v : Word} {i j : Nat}
    (e : read u (stamp u i)=read v (stamp v j)) :
    together u v (stamp u (i+1)) (stamp v (j+1)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · rw [Nat.add_zero (stamp u (i+1)),Nat.add_zero (stamp v (j+1)),Tail.Mirror.nextPhase,Tail.Mirror.nextPhase,e]
    rw [Nat.add_zero (stamp u (i+1)),Nat.add_zero (stamp v (j+1)),stamp,stamp,produced,produced,e]
  | succ n ih =>
    have t : table source (stamp u (i+1)+n)=table source (stamp v (j+1)+n) :=
      congrArg birth ih.1
    rw [Nat.add_succ (stamp u (i+1)) n,Nat.add_succ (stamp v (j+1)) n,phase.add,phase.add,tick,tick,ih.1,ih.2,t]
    exact ⟨rfl,rfl⟩

theorem exactRun (x w : Word) :
    together (run x x w) w (stamp (run x x w) (Tail.Mirror.time x x+1)) (stamp w 1) := by
  apply meet (j:=0)
  exact launch x (scan 0 w)

variable {x y : Word}

theorem survives (l : x≠y) (w : Word) : ∀t,line source (run x y w) t≠[] :=
  fun t e => l ((binary x y w).mp ⟨t,e⟩).1

theorem cycle (l : order x y=.lt) (w : Word) : Cycles (run x y w) := by
  have e := reports x y (scan 0 w)
  dsimp only at e
  rw [l] at e
  let i := Tail.Mirror.time x y
  let u := run x y w
  change result (read u (stamp u i)) .lt at e
  have a : turns (read u (stamp u i)) 2=read u (stamp u i) := by
    cases h : read u (stamp u i) with
    | mk p z =>
      rw [h] at e
      obtain ⟨rfl,g,_⟩ := e
      exact Tail.Mirror.spin g
  have neq : x≠y := fun g => by
    have c := (Tail.Mirror.sameOrder x y).mpr g
    rw [l] at c
    contradiction
  apply Tail.Mirror.cycleOf (i:=i) (j:=i+2) (by omega) _ (survives neq w)
  rw [Fifo.exact,Fifo.exact,turns.add,←Fifo.exact]
  exact a.symm

theorem growth (l : order x y=.gt) (w : Word) : ¬Bounded (run x y w) := by
  rintro ⟨b,g⟩
  let i := Tail.Mirror.time x y
  let u := run x y w
  have e := reports x y (scan 0 w)
  dsimp only at e
  rw [l] at e
  change result (read u (stamp u i)) .gt at e
  have z : (read u (stamp u (i+3*(b+1)))).ones.length≤b :=
    Nat.le_trans (Suffix.boundScan _ _) (g _)
  rw [Fifo.exact,turns.add,←Fifo.exact] at z
  cases h : read u (stamp u i) with
  | mk p v =>
    rw [h] at e z
    obtain ⟨rfl,t,m⟩ := e
    have a : 0<Tail.Mirror.rate v :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨m,by decide⟩)
    have f := Nat.mul_le_mul_left (b+1) a
    rw [Tail.Mirror.grow t] at z
    change v.length+(b+1)*Tail.Mirror.rate v≤b at z
    omega

theorem branch (x y w : Word) :
    match order x y with
    | .lt => Cycles (run x y w)
    | .eq => together (run x y w) w (stamp (run x y w) (Tail.Mirror.time x y+1)) (stamp w 1)
    | .gt => ¬Bounded (run x y w) := by
  cases e : order x y with
  | lt => exact cycle e w
  | gt => exact growth e w
  | eq => rw [(Tail.Mirror.sameOrder x y).mp e];exact exactRun y w

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Compare
