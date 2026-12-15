import Rule30.DoubleTapePentFrontRead

/-!
The same packet interface accepts the output of every remote write.
The following tape, distance and command digit never depend on the
current packet or any edits performed along its path.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
open Two.Feedback Control Routing.Op Rule30.Packet
open Five.Guarded (after after_after)
set_option Elab.async false

structure Cell where
  count : Nat
  offset : Offset
  digit : Bool

namespace Cell
def gap (p : Cell) := distance p.count p.offset
def ticks (p : Cell) := 66+p.gap
def cells (p : Cell) := 96+2*p.gap
def drift (p : Cell) := 30+p.gap
def date (p : Cell) := 14+p.gap
def site (p : Cell) : Int := -7-↑p.gap
def make (p : Cell) (y : Row) := source ((Rewrite.spacer p.gap).load (pending p.digit y))
def next (p : Cell) (s : State) := act p.offset p.digit s
def flip (p : Cell) := {p with digit := !p.digit}
def face (p : Cell) (x : Row) := Rewrite.wait (Recurrent.frame x 1) p.gap
def written (p : Cell) (x : Row) := run (p.face x) 1
def finish (p : Cell) (x : Row) := Five.Guarded.after x p.ticks p.cells
def edit (p : Cell) (x : Row) := Recurrent.toggle (p.written x) (-1)

variable {p : Cell} {x y z : Row} {s : State} {n : Nat} {b : Bool}

theorem preserve (p : Cell) (e : Pins x n y) :
    Pins (p.make x) (p.cells+n) (p.make y) := by
  rw [show p.cells+n=19+((Rewrite.spacer p.gap).width+(77+n)) by
    simp only [cells,Rewrite.spacer];omega]
  exact source.pins (Routing.Op.preserve (Rewrite.safe_gap _) (pending.pins _ e))

theorem transport (a : Five.Held x (p.make y) s) :
    LeftEq (p.face x) (pending p.digit y) ∧
    Has (p.face x) 0 (width s) (phase p.offset s) :=
  across (n:=p.count) (r:=p.offset) (y:=pending p.digit y) a

theorem pin (a : Five.Held x (p.make y) s) : p.written x (-1)=(p.digit ^^ active s) :=
  write (transport a).1 (transport a).2

theorem written_eq (p : Cell) (x : Row) :
    p.written x=Five.Guarded.after x p.date (20+2*p.gap) := by
  rw [written,face,wait_eq,Three.Cards.recurrent_after,Three.Cards.run_after,
    after_after,after_after]
  rw [show 13*1+(p.gap+1)=p.date by unfold date;omega,
    show 19*1+(2*p.gap+1)=20+2*p.gap by omega]

theorem where_write (p : Cell) (x : Row) (j : Int) :
    p.written x j=run x p.date (p.site+1+j) := by
  rw [written_eq,Five.Guarded.after,shift,Ruler.frame]
  unfold date site
  congr 1 <;> omega

theorem observed (a : Five.Held x (p.make y) s) :
    run x p.date p.site=(p.digit ^^ active s) := by
  have e := pin a
  rwa [where_write,show p.site+1+ -1=p.site by omega] at e

theorem finish_eq (p : Cell) (x : Row) :
    Recurrent.frame (p.written x) 4=p.finish x := by
  rw [written_eq,Three.Cards.recurrent_after,after_after,finish]
  rw [show p.date+13*4=p.ticks by unfold date ticks;omega,
    show 20+2*p.gap+19*4=p.cells by unfold cells;omega]

theorem accept (a : Five.Held x (p.make y) s)
    (same : ∀ j : Int, j<↑(size p.offset s) → j≠ -1 → z j=p.written x j)
    (bit : z (-1)=(b ^^ active s)) :
    LeftEq z (Dense.load (codes (b ^^ active s)) y) ∧
      Five.Held (Recurrent.frame z 4) y (act p.offset b s) :=
  read (transport a).1 (transport a).2 same bit

structure Trace (p : Cell) (x y : Row) (s : State) : Prop where
  before : Has (p.face x) 0 (width s) (phase p.offset s)
  low : p.face x (-2)=p.digit
  remote : run x p.date p.site=(p.digit ^^ active s)
  command : LeftEq (p.written x) (Dense.load (codes (p.digit ^^ active s)) y)
  answer : Five.Held (p.finish x) y (p.next s)

theorem trace (a : Five.Held x (p.make y) s) : p.Trace x y s := by
  have e := accept (b:=p.digit) a (fun _ _ _ => rfl) (pin a)
  rw [finish_eq] at e
  exact ⟨(transport a).2,(pair (transport a).1).2,observed a,e.1,e.2⟩

theorem single (p : Cell) (x : Row) (j : Int) :
    p.edit x j≠p.written x j ↔ j= -1 := Recurrent.toggle_one _ _ _

theorem switched (a : Five.Held x (p.make y) s) :
    Five.Held (Recurrent.frame (p.edit x) 4) y (p.flip.next s) := by
  have b : p.edit x (-1)=(!p.digit ^^ active s) := by
    rw [edit,Recurrent.toggle,if_pos rfl,pin a]
    cases p.digit <;> cases active s <;> rfl
  exact (accept (z:=p.edit x) (b:=!p.digit) a (fun _ _ h => if_neg h) b).2

theorem changed (p : Cell) (s : State) : p.flip.next s≠p.next s := toggled _ _ _

end Cell
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
