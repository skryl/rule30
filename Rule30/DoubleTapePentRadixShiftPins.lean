import Rule30.DoubleTapePentRadixShiftRead

/-! The chosen v command is editable separately from u. When a
pending one occupies the first write, the remaining two sites can
also be changed individually, including after both data commands. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Hub (first replace)
open Fir (view)
open Recurrent (frame)
open Pair (bits digits)
open Three (Pin)

def Out1 (x y : Row) (h j u v : Bool) :=
  Pin x 2402 (tail2 v y) first (emit1 h j u)
def Out2 (x y : Row) (h j u v : Bool) :=
  Pin x 1460 (tail3 (Seven.close y)) first (emit2 h j u v)
def Out3 (x y : Row) (h j u v : Bool) :=
  Pin x 518 (Seven.close y) first (emit3 h j u v)

variable {x y : Row} {h j u v : Bool}

theorem In1.emit (s : In1 x y h j u v) : Out1 (run x 1025) y h j u v :=
  Triple.emit (post:=post1) (y:=tail2 v y) s sizes.2.2.2.1 _ (exit1 h j u)

theorem Out1.bit (s : Out1 x y h j u v) : x 2402=left h j u :=
  (Pin.value s).trans (digits _ _ _).1

theorem Out1.next (s : Out1 x y h j u v) : In2 (run x 1016) y h j u v := by
  have r := Pin.taken s (first (emit1 h j u))
  rw [Pin.same s,emit1,(digits _ _ _).1,shifted] at r
  have a := Held.step (a:=pre2) (y:=Cell.gate v (Seven.stage post2 (tail3 (Seven.close y)))) r
  change Held _ _ (apply pre2 (Three.output (hold1 h j u))) at a
  rw [sizes.2.1,enter2] at a
  have q := Cell.emit (v:=v) (i:=pinB h j u) (y:=Seven.stage post2 (tail3 (Seven.close y))) a
  have e : frame (frame (view (run x 93) (2402-50)) 53) 18=view (run x 1016) (1921+5) := by
    rw [←Recurrent.frame_add]
    funext k
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at q

theorem In2.bit (s : In2 x y h j u v) : x 1921=v := (Cell.Contact.pins s).1

theorem In2.set (s : In2 x y h j u v) (b : Bool) : In2 (replace x 1921 b) y h j u b := by
  have r := Cell.Contact.set s b
  have e : replace (view x (1921+5)) (-5) b=view (replace x 1921 b) (1921+5) := by
    funext k
    simp only [replace,view,show (1921:Int)+5+k=1921 ↔ k= -5 by omega]
  rwa [e] at r

theorem In2.emit (s : In2 x y h j u v) : Out2 (run x 1025) y h j u v := by
  have a := Held.step (a:=post2) (y:=Toggle.gate (tail3 (Seven.close y))) (Cell.Contact.read s)
  rw [sizes.2.2.2.2.1,exit2] at a
  have e : frame (frame (view x (1921+5)) 7) 61=view (run x 884) 1518 := by
    rw [←Recurrent.frame_add]
    funext k
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rw [e] at a
  have q := Pin.enter (y:=tail3 (Seven.close y)) (o:=first) (i:=emit2 h j u v) a
  rwa [←run_add] at q

theorem Out2.bit (s : Out2 x y h j u v) : x 1460=middle h j u v :=
  (Pin.value s).trans (digits _ _ _).1

theorem Out2.next (s : Out2 x y h j u v) : In3 (run x 1016) y h j u v := by
  have q := Triple.send (z:=1460) (pre:=pre3) (post:=post3) (y:=Seven.close y)
    (v:=false) s sizes.2.2.1 (first (emit2 h j u v)) (pick h j u v)
  rw [Pin.same s,emit2,(digits _ _ _).1,shifted] at q
  exact q (enter3 h j u v)

theorem Out2.send (s : Out2 x y true true u v) (b : Bool) :
    In3 (run (replace x 1460 b) 1016) y true true b v := by
  apply Triple.send (z:=1460) (pre:=pre3) (post:=post3) (y:=Seven.close y)
    (v:=false) s sizes.2.2.1 b (pick true true b v)
  rw [emit2,shifted]
  exact enter3 true true b v

theorem In3.emit (s : In3 x y h j u v) : Out3 (run x 1025) y h j u v :=
  Triple.emit (post:=post3) (y:=Seven.close y) s sizes.2.2.2.2.2 _ (exit3 h j u v)

theorem Out3.bit (s : Out3 x y h j u v) : x 518=right h j v :=
  (Pin.value s).trans (digits _ _ _).1

theorem Out3.send (s : Out3 x y h j u v) (b : Bool) :
    Packet (run (replace x 518 b) 1107) y (bits (left h j u) (middle h j u v) b) := by
  have q := Pin.taken s b
  rw [emit3,shifted] at q
  exact Seven.Released.close (x:=replace x 518 b) (i:=bits (left h j u) (middle h j u v) b) q

theorem Out3.finish (s : Out3 x y h j u v) :
    Packet (run x 1107) y (store h j u v) := by
  have q := s.send (right h j v)
  have w := Pin.same s
  rw [emit3,(digits _ _ _).1] at w
  rwa [w] at q

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
