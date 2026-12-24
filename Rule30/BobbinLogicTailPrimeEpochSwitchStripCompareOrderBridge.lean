import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchOrbit

/-! Place a new program west of a remote computation. Only the
history of the two boundary sites *before* the rendezvous is needed
to compile the western part. Its evolution thereafter is unrestricted. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (Agree ray)
open Commands (Op)

def east (x : Row) (t : Nat) := shift (ray x t) (2*↑t)

def pair (x : Row) : Op := (x 1,x 2)

def line (x : Row) (k : Int) (t : Nat) : Op := pair (shift (east x t) (-k))

theorem site (x : Row) (t : Nat) (j : Int) : east x t j=Rule30.run x t (↑t+j) := by
  rw [east,shift,ray,show 2*↑t+j-↑t=↑t+j by omega]

theorem zero (x : Row) : east x 0=x := by funext j;simp [site,Rule30.run]

theorem add (x : Row) (t n : Nat) : east (east x t) n=east x (t+n) := by
  funext j
  rw [east,east,east,translate,←Carrier.add,shift,shift,shift]
  congr 1
  omega

theorem stepEast (x : Row) (t : Nat) (j : Int) :
    east x (t+1) j=localRule (east x t j) (east x t (j+1)) (east x t (j+2)) := by
  simp only [east,shift,Carrier.advance]
  congr 2 <;> omega

theorem suffix {x y : Row} (h : ∀i : Int,0<i → x i=y i) (t : Nat) :
    ∀i : Int,0<i → east x t i=east y t i := by
  induction t with
  | zero => rwa [zero,zero]
  | succ t ih =>
    intro i l
    rw [stepEast,stepEast,ih i l,ih (i+1) (by omega),ih (i+2) (by omega)]

def back (u : Op) (y : Row) := shift (Commands.undo u y) (-2)

private theorem rewindOne {x y : Row} {u : Op}
    (w : Agree 0 x (back u y)) (r : pair x=u) : Agree 0 (east x 1) y := by
  have h : Agree 0 (shift x 2) (Commands.undo u y) := by
    have f : head (Commands.undo u y)=pair x := (front (fun _ _ => rfl)).trans r.symm
    rw [head,pair,Prod.mk.injEq] at f
    intro i l
    by_cases b : i=0
    · subst i;exact f.2.symm
    by_cases a : i= -1
    · subst i;exact f.1.symm
    rw [shift,w _ (by omega),back,shift,show (-2:Int)+(2+i)=i by omega]
  have z := firstTick h
  rw [translate] at z
  exact z

def compile (c : Nat → Op) (y : Row) : Nat → Row
  | 0 => y
  | t+1 => back (c 0) (compile (fun i => c (i+1)) y t)

theorem arrive {x y : Row} {c : Nat → Op} {t : Nat} (w : Agree 0 x (compile c y t))
    (r : ∀i : Nat,i<t → pair (east x i)=c i) : Agree 0 (east x t) y := by
  induction t generalizing x c with
  | zero => rw [zero];exact w
  | succ t ih =>
    have a := r 0 (by omega)
    rw [zero] at a
    rw [Nat.add_comm,←add]
    apply ih (rewindOne w a)
    intro i h
    rw [add,Nat.add_comm]
    exact r _ (by omega)

def join (c : Nat → Op) (y : Row) (t : Nat) (x : Row) (k : Int) : Row :=
  fun j => if j≤0 then compile c y t j else x (j-k)

theorem follows (c : Nat → Op) (y : Row) (t : Nat) (x : Row) (k : Int) (i : Nat) :
    pair (east (join c y t x k) i)=line x k i := by
  have h : ∀j : Int,0<j → join c y t x k j=shift x (-k) j := by
    intro j b
    rw [join,if_neg (by omega),shift,show j-k= -k+j by omega]
  rw [pair,suffix h i 1 (by decide),suffix h i 2 (by decide),east,translate,line,east]
  simp only [pair,shift]
  congr 2 <;> omega

theorem transfer {x : Row} {t : Nat} {k : Int} {c : Nat → Op} {q : Bool}
    (p : ∀i : Nat,i<t → line x k i=c i) (r : line x k t=(q,true)) (y : Row) :
    Latch.enters (east (join c y t x k) t) y q := by
  refine ⟨arrive (c:=c) ?_ ?_,?_⟩
  · intro j b
    rw [join,if_pos b]
  · intro i l
    rw [follows,p _ l]
  · have a := (follows c y t x k t).trans r
    rw [pair,Prod.mk.injEq] at a
    exact a

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
