import Rule30.DoubleTapePentFrontCell

/-!
Any finite sequence of westbound rewrites fits between a single
release and return. Every pulse uses the resulting eight-cell packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
open Two.Feedback Routing.Op
open Five.Guarded (after_after)
set_option Elab.async false

abbrev Program := List Cell

def load : Program → Row → Row
  | [],y => y
  | p::ps,y => p.make (load ps y)

def ticks : Program → Nat
  | [] => 0
  | p::ps => p.ticks+ticks ps

def cells : Program → Nat
  | [] => 0
  | p::ps => p.cells+cells ps

def drift : Program → Nat
  | [] => 0
  | p::ps => p.drift+drift ps

def cost (ps : Program) := ticks ps+10*drift ps

def eval : Program → State → State
  | [],s => s
  | p::ps,s => eval ps (p.next s)

def finish (ps : Program) (x : Row) := Five.Guarded.after x (ticks ps) (cells ps)

variable {ps us : Program} {p : Cell} {x y : Row} {s : State} {n : Nat}

theorem lengths (ps : Program) : cells ps=ticks ps+drift ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [cells,ticks,drift,ih,Cell.cells,Cell.ticks,Cell.drift];omega

theorem cost_cons (p : Cell) (ps : Program) : cost (p::ps)=366+11*p.gap+cost ps := by
  rw [cost,ticks,drift,cost,Cell.ticks,Cell.drift];omega

theorem cost_append (us ps : Program) : cost (us++ps)=cost us+cost ps := by
  induction us with
  | nil => simp [cost,ticks,drift]
  | cons p us ih => rw [List.cons_append,cost_cons,cost_cons,ih];omega

theorem load_append (us ps : Program) (y : Row) : load (us++ps) y=load us (load ps y) := by
  induction us with
  | nil => rfl
  | cons p us ih => rw [List.cons_append,load,load,ih]

theorem eval_append (us ps : Program) (s : State) : eval (us++ps) s=eval ps (eval us s) := by
  induction us generalizing s with
  | nil => rfl
  | cons p us ih => rw [List.cons_append,eval,eval,ih]

theorem preserve (ps : Program) (e : Pins x n y) :
    Pins (load ps x) (cells ps+n) (load ps y) := by
  induction ps with
  | nil => simpa only [cells,load,Nat.zero_add] using e
  | cons p ps ih =>
    rw [load,load,cells,Nat.add_assoc]
    exact p.preserve ih

theorem chain (a : Five.Held x (load ps y) s) :
    Five.Held (finish ps x) y (eval ps s) := by
  induction ps generalizing x s with
  | nil =>
    have eq : finish [] x=x := by
      funext j
      simp [finish,Five.Guarded.after,ticks,cells,shift,Ruler.origin]
    rw [eq];exact a
  | cons p ps ih =>
    rw [load] at a
    have e := ih (Cell.trace a).answer
    rw [finish,Cell.finish,after_after] at e
    exact e

theorem advance (a : Five.Held x (load (us++ps) y) s) :
    Five.Held (finish us x) (load ps y) (eval us s) := by
  rw [load_append] at a
  exact chain a

theorem trace (a : Five.Held x (load (us++p::ps) y) s) :
    p.Trace (finish us x) (load ps y) (eval us s) :=
  Cell.trace (p:=p) (advance (us:=us) (ps:=p::ps) a)

theorem command (a : Five.Held x (load (us++p::ps) y) s) :
    run x (ticks us+p.date) (p.site-(drift us:Int))=(p.digit ^^ active (eval us s)) := by
  have e := (trace a).remote
  have eq : finish us x=fun j => run x (ticks us) (j-↑(drift us)) := by
    funext j
    rw [finish,Five.Guarded.after,shift,Ruler.frame,lengths]
    congr 1 <;> omega
  rwa [eq,Recurrent.translate,←run_add] at e

theorem switched (a : Five.Held x (load (us++p::ps) y) s) :
    let z := p.edit (finish us x)
    Five.Held (finish ps (Recurrent.frame z 4)) y (eval (us++p.flip::ps) s) := by
  rw [eval_append,eval]
  exact chain (Cell.switched (p:=p) (advance (us:=us) (ps:=p::ps) a))

theorem spacing (a : Five.Held x (p.make y) s) :
    let z := Recurrent.frame x 1
    z (-2-2*(p.gap:Int))=p.digit ∧
      ∀ j : Int, -2-2*(p.gap:Int)<j → j<0 → z j=false := by
  let z := Recurrent.frame x 1
  have l : Down (fun j => z (j+2)) ((Rewrite.spacer p.gap).load (pending p.digit y)) := by
    intro j hi
    rw [shift,show j+ -2+2=j by omega]
    exact (launch (y:=(Rewrite.spacer p.gap).load (pending p.digit y)) a).1 j hi
  have d := Rewrite.digit (k:=p.gap) (d:=p.digit)
    (y:=Control.Dense.load (codes false) y) l
  have g := Rewrite.gap (k:=p.gap) (d:=p.digit)
    (y:=Control.Dense.load (codes false) y) l
  rw [show (-4:Int)-2*(p.gap:Int)+2= -2-2*(p.gap:Int) by omega] at d
  refine ⟨d,fun j lo hi => ?_⟩
  have e := g (j-2) (by omega) (by omega)
  rwa [Int.sub_add_cancel] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
