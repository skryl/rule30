import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderTape

/-! The invariant refers to the complete remaining western half-row.
In particular the previously written bit is the new physical input
even when the following waiting intervals are arbitrarily long. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order
open Carrier (Agree ray)

def ticks : List Cell → Nat
  | [] => 0
  | c::cs => c.ticks+ticks cs

def eval (q : Bool) (cs : List Cell) := cs.foldl (fun v c => c.next v) q

def checkpoint (x : Row) (cs : List Cell) := shift (ray x (ticks cs)) (2*↑cs.length)

def seed (cs : List Cell) (q : Bool) : Row := fun i =>
  if i≤0 then tape cs i else if i=1 then q else decide (i=2)

theorem start (cs : List Cell) (q : Bool) : valid (seed cs q) cs q := by
  refine ⟨?_,rfl,rfl⟩
  intro i l
  rw [seed,if_pos l]

theorem east (cs : List Cell) (q : Bool) (i : Int) (l : 2<i) :
    seed cs q i=false := by
  rw [seed,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem single (cs : List Cell) (i : Int) (l : i≠1) :
    seed cs false i=seed cs true i := by simp [seed,l]

theorem translate (x : Row) (i : Int) (n : Nat) :
    ray (shift x i) n=shift (ray x n) i := by
  induction n with
  | zero => funext j;simp [ray,Rule30.run,shift]
  | succ n ih =>
    funext j
    rw [Carrier.advance,ih]
    simp only [shift,Carrier.advance]
    rw [show i+(j-2)=i+j-2 by omega,show i+(j-1)=i+j-1 by omega]

theorem compose (x : Row) (c : Cell) (cs : List Cell) :
    checkpoint x (c::cs)=checkpoint (advance x c) cs := by
  funext j
  rw [checkpoint,checkpoint,advance,translate,ticks,Carrier.add,shift,shift,shift,
    List.length_cons,show 2*↑(cs.length+1:Nat)+j=(2:Int)+(2*↑cs.length+j) by omega]

theorem prefixRun {x : Row} {cs rest : List Cell} {q : Bool}
    (h : valid x (cs++rest) q) : valid (checkpoint x cs) rest (eval q cs) := by
  induction cs generalizing x q with
  | nil =>
    have g : checkpoint x []=x := by funext j;simp [checkpoint,shift,ticks,ray,Rule30.run]
    rw [g]
    exact h
  | cons c cs ih =>
    rw [compose]
    exact ih (restored h)

theorem current {x : Row} {cs rest : List Cell} {q : Bool}
    (h : valid x (cs++rest) q) :
    let y := Rule30.run x (ticks cs)
    let i : Int := 2*↑cs.length+1-↑(ticks cs)
    y i=eval q cs ∧ y (i+1)=true ∧ ∀j : Int,j≤0 → y (i-1+j)=tape rest j := by
  obtain ⟨g,u,v⟩ := prefixRun h
  refine ⟨u,?_,?_⟩
  · dsimp only
    rw [show 2*↑cs.length+1-↑(ticks cs)+1=(2:Int)*↑cs.length+2-↑(ticks cs) by omega]
    exact v
  intro j l
  rw [show 2*↑cs.length+1-↑(ticks cs)-1+j=(2:Int)*↑cs.length+j-↑(ticks cs) by omega]
  exact g j l

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
