import Rule30.DoubleTapePentFrontTrain

/-!
One pentad release and return surround an arbitrary finite train of
rewrites. All cells below the returning station execute the requested
continuation on the same orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
open Two.Feedback Routing.Op
open Five.Guarded (after_after)
set_option Elab.async false

def margin (ps : Program) := 404+drift ps
def period (ps : Program) := 5836+cost ps
def make (ps : Program) (y : Row) := unpack (load ps (supply (margin ps) y))
def next (ps : Program) (q : State) := decode (eval ps (label q))
def stage (x : Row) (us : Program) := finish us (port x 41)
def date (us : Program) (p : Cell) := 533+ticks us+p.date
def cut (us : Program) (p : Cell) := 781+cells us+(20+2*p.gap)
def site (us : Program) (p : Cell) : Int := -248+p.site-(drift us:Int)
def edit (x : Row) (us : Program) (p : Cell) :=
  Recurrent.toggle (run x (date us p)) (site us p)

variable {ps us : Program} {p : Cell} {x y : Row} {q : State} {n : Nat}

theorem balance (ps : Program) :
    533+ticks ps+(455+Quad.time (margin ps))=period ps ∧
    781+cells ps+(611+Quad.cells (margin ps))=period ps := by
  have := lengths ps
  unfold margin period cost Quad.time Quad.cells
  omega

theorem make.pins (ps : Program) (e : Pins x n y) :
    Pins (make ps x) (period ps+n) (make ps y) := by
  rw [show period ps+n=779+(cells ps+(613+Quad.cells (margin ps)+n)) by
    have := (balance ps).2;omega]
  exact unpack.pins (preserve ps (supply.pins _ e))

theorem released (l : Down x (make ps y)) (h : Mode x q) :
    Five.Held (port x 41) (load ps (supply (margin ps) y)) (label q) := release l h

theorem advanced (l : Down x (make (us++ps) y)) (h : Mode x q) :
    Five.Held (stage x us) (load ps (supply (margin (us++ps)) y)) (eval us (label q)) :=
  advance (us:=us) (ps:=ps) (released l h)

theorem trace_at (l : Down x (make (us++p::ps) y)) (h : Mode x q) :
    p.Trace (stage x us) (load ps (supply (margin (us++p::ps)) y)) (eval us (label q)) :=
  Cell.trace (p:=p) (advanced (us:=us) (ps:=p::ps) l h)

theorem send (l : Down x (make ps y)) (h : Mode x q) :
    Down (run x (period ps)) y ∧ Mode (run x (period ps)) (next ps q) := by
  have z := Pent.send (q:=next ps q) (x:=stage x ps) (d:=margin ps) (y:=y)
    (by rw [next,encode_decode];exact chain (released l h))
  dsimp only at z
  rw [stage,finish,at533,after_after,after_after,←Nat.add_assoc 533,←Nat.add_assoc 781,(balance ps).1,(balance ps).2,
    ←Three.Cards.run_after] at z
  exact z

theorem address (us : Program) (p : Cell) :
    site us p=(date us p:Int)-cut us p-1 := by
  have := lengths us
  unfold date cut site Cell.date Cell.site
  omega

theorem written (x : Row) (us : Program) (p : Cell) :
    p.written (stage x us)=Five.Guarded.after x (date us p) (cut us p) := by
  rw [stage,finish,at533,Cell.written_eq,after_after,after_after,←Nat.add_assoc 533,←Nat.add_assoc 781]
  rfl

theorem pin (l : Down x (make (us++p::ps) y)) (h : Mode x q) :
    run x (date us p) (site us p)=(p.digit ^^ active (eval us (label q))) := by
  have e := Cell.pin (p:=p) (advanced (us:=us) (ps:=p::ps) l h)
  rw [written,Five.Guarded.after,shift,Ruler.frame,
    show -1+ -(cut us p:Int)+date us p=site us p by rw [address];omega] at e
  exact e

theorem edit_single (x : Row) (us : Program) (p : Cell) (j : Int) :
    edit x us p j≠run x (date us p) j ↔ j=site us p := Recurrent.toggle_one _ _ _

theorem edit_eq (x : Row) (us : Program) (p : Cell) :
    p.edit (stage x us)=Five.Guarded.after (edit x us p) 0 (cut us p-date us p) := by
  have neg : site us p< -1 := by unfold site Cell.site;omega
  have a := address us p
  funext j
  rw [Cell.edit,written,edit]
  simp only [Five.Guarded.after,shift,Ruler.frame,run,Int.ofNat_zero,Int.add_zero,
    Recurrent.toggle]
  rw [show j+ -↑(cut us p-date us p:Nat)=j+ -(cut us p:Int)+date us p by omega]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem ticks_append (us ps : Program) : ticks (us++ps)=ticks us+ticks ps := by
  induction us with
  | nil => simp [ticks]
  | cons p us ih => rw [List.cons_append,ticks,ticks,ih,Nat.add_assoc]

theorem cells_append (us ps : Program) : cells (us++ps)=cells us+cells ps := by
  induction us with
  | nil => simp [cells]
  | cons p us ih => rw [List.cons_append,cells,cells,ih,Nat.add_assoc]

theorem returned_edit (l : Down x (make (us++p::ps) y)) (h : Mode x q) :
    let z := run (edit x us p) (period (us++p::ps)-date us p)
    Down z y ∧ Mode z (next (us++p.flip::ps) q) := by
  let d := margin (us++p::ps)
  let z := finish ps (Recurrent.frame (p.edit (stage x us)) 4)
  have e := Pent.send (q:=next (us++p.flip::ps) q) (x:=z) (d:=d) (y:=y) (by
    rw [next,encode_decode]
    exact Front.switched (us:=us) (p:=p) (ps:=ps) (released l h))
  obtain ⟨a,b⟩ := balance (us++p::ps)
  rw [ticks_append,ticks,Cell.ticks] at a
  rw [cells_append,cells,Cell.cells] at b
  have low := address us p
  have neg : site us p< -1 := by unfold site Cell.site;omega
  have t : 0+(13*4+(ticks ps+(455+Quad.time d)))=period (us++p::ps)-date us p := by
    unfold d date Cell.date;omega
  have w : cut us p-date us p+(19*4+(cells ps+(611+Quad.cells d)))=
      period (us++p::ps)-date us p := by
    unfold d
    have := lengths us
    unfold cut date Cell.date at *
    omega
  dsimp only [z] at e
  rw [finish,edit_eq,Three.Cards.recurrent_after,after_after,after_after,after_after,t,w,
    ←Three.Cards.run_after] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
