import Rule30.DoubleTapePentAdder

/-!
Choose any actual sum bit in an arbitrary-length physical adder.
Either value may be written there. No other bit is touched. The
next carry flips iff the sum bit was changed, and the subsequent
computation uses the same operand literals and lower continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Adder
open Two.Feedback
open Five.Add (Column swap)
open Five.Add.Word (propagates)
open Recurrent (toggle)
set_option Elab.async false

def alter (x : Row) (k i : Nat) (e : Bool) :=
  if e then toggle (run x (date k i)) (site k i) else run x (date k i)

def after (z : Row) (k i : Nat) : Row := fun j => run z 48 (j-92-↑k-60*↑i)

def remaining (k i n : Nat) := time k (i+1+n)-date k i

def forwarded (l : List Column) (u : Column) (b e : Bool) := u.carry (Five.Add.Word.carry l b) ^^ e
def endBit (l : List Column) (u : Column) (r : List Column) (b e : Bool) :=
  Five.Add.Word.carry r (forwarded l u b e)

theorem one (x : Row) (k i : Nat) (j : Int) :
    alter x k i true j≠run x (date k i) j ↔ j=site k i := Recurrent.toggle_one _ _ _

theorem lengths (k i n : Nat) :
    date k i+remaining k i n=time k (i+1+n) := by unfold remaining time date;omega

theorem shifted (x : Row) (k i : Nat) (e : Bool) :
    swap (atBit x k i) e=fun j => alter x k i e (j-32-↑k-60*↑i) := by
  funext j
  have t : date k i=k+66+130*i+82 := by unfold date;omega
  cases e <;> simp only [swap,alter,if_true,Bool.false_eq_true,if_false,toggle,translate,t,
    show (j-32-↑k-60*↑i=site k i)=(j= -33) by apply propext;unfold site;omega]

theorem moved (x : Row) (k i : Nat) (e : Bool) :
    Five.Add.finish (swap (atBit x k i) e)=after (alter x k i e) k i := by
  funext j
  rw [Five.Add.finish,shifted]
  rw [show (fun a : Int => alter x k i e (a-32-↑k-60*↑i))=
      (fun a => alter x k i e (a-(32+↑k+60*↑i))) by funext a;apply congrArg;omega,
    Recurrent.translate,after]
  congr 1;omega

variable {x y z : Row} {k : Nat} {u : Column} {l r : List Column} {b : Bool}

theorem Ready.written (h : Ready x k (l++u::r) y b) (e : Bool) :
    alter x k l.length e (site k l.length)=(u.total (Five.Add.Word.carry l b) ^^ e) := by
  have a := Column.raw h.column.head e
  rw [shifted] at a
  exact a

theorem Ready.edited (h : Ready x k (l++u::r) y b) (e : Bool) :
    Five.Add.Word.Active r (after (alter x k l.length e) k l.length)
      (supply (op k (l++u::r)).drift y) (forwarded l u b e) := by
  have a := h.column.changed e
  rwa [moved] at a

theorem Ready.rail (h : Ready x k (l++u::r) y b) (e : Bool) :
    let v := run (alter x k l.length e) 48
    v (-89-↑k-60*↑l.length)=forwarded l u b e ∧
    v (-87-↑k-60*↑l.length)=(!(forwarded l u b e)) := by
  have a := (h.edited e).rails
  unfold after at a
  exact a

theorem Ready.pass (h : Ready x k (l++u::r) y b) (e : Bool) (ne : u.x≠u.y) :
    let z := alter x k l.length e
    run z 48 (-87-↑k-60*↑l.length)=z (site k l.length) := by
  dsimp only
  rw [(h.rail e).2,h.written,forwarded]
  have eq (s : Bool) : (!(u.carry s ^^ e))=(u.total s ^^ e) := by
    unfold Column.carry Column.total
    revert ne
    cases u.x <;> cases u.y <;> cases e <;> cases s <;> decide
  exact eq _

theorem home (z : Row) (k i n d : Nat) (a : d=188+k+60*(i+1+n)) :
    Five.Guarded.after (Recurrent.frame (after z k i) (10*n))
      (455+Quad.time d) (611+Quad.cells d)=run z (remaining k i n) := by
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,
    show after z k i=(fun a => run z 48 (a-(92+↑k+60*↑i))) by
      funext a;unfold after;congr 1;omega,
    Recurrent.translate,←run_add]
  refine congr (congrArg (run z) ?_) ?_ <;>
    simp only [remaining,date,time,Quad.time,Quad.cells] <;> omega

theorem Ready.resume (h : Ready x k (l++u::r) y b) (e : Bool) :
    let v := run (alter x k l.length e) (remaining k l.length r.length)
    Down v y ∧ Mode v (phase (endBit l u r b e)) := by
  have a := (h.edited e).done
  have t := Pent.send (d:=(op k (l++u::r)).drift) (q:=phase (endBit l u r b e)) (y:=y)
    (x:=Five.Add.Word.launch r (after (alter x k l.length e) k l.length))
    (by rw [←back,encode_decode];exact a)
  dsimp only at t
  rw [Five.Add.Word.launch,home _ _ _ _ _ (by
    rw [drift,List.length_append,List.length_cons];omega)] at t
  exact t

theorem Ready.next_command {m : Nat} {w : List Column} (h : Ready x k (l++u::r) ((op m w).make y) b) (e : Bool)
    (ne : u.x≠u.y) (p : propagates r) :
    let z := alter x k l.length e
    run z (remaining k l.length r.length+(m+1)) (-3-↑m)=z (site k l.length) := by
  obtain ⟨a,t⟩ := h.resume e
  have v := (Rewrite.Pass.natural (p:=op m w) a (Rewrite.at_phase t)).pin
  dsimp only
  rw [run_add]
  refine v.trans ?_
  rw [show (op m w).digit=false by rfl,Bool.false_xor,endBit,Five.Add.Word.through r p,
    h.written,forwarded]
  have eq (s : Bool) : (!(u.carry s ^^ e))=(u.total s ^^ e) := by
    unfold Column.carry Column.total
    revert ne
    cases u.x <;> cases u.y <;> cases e <;> cases s <;> decide
  exact eq _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Adder
