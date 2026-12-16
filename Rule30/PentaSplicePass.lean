import Rule30.PentaSpliceJoin

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

def proof (p b d c : Bool) : Dense.Steps := [

  [(8,"33331"),(8,"3311131"),(8,"3133111"),(8,"3111331")],
  [(7,"31333"),(6,"1313131"),(9,"33313"),(8,"113113111")],
  [(6,"1131331"),(7,"13333"),(8,"3313111"),(8,"3111331")],
  [(7,"1131133"),(6,"1313131"),(9,"33313"),(8,"113113111")],
  [(6,"33331"),(7,"13333"),(8,"3313111"),(8,"3111331")],
  [(7,"31333"),(6,"1313131"),(9,"33313"),(8,"113113111")],
  [(12,"33331"),(14,"31333"),(11,"111313111"),(11,"33331")],
  [(11,"33331"),(7,"311111131"),(9,"33313"),(8,"113113111")],
  [(8,"33331"),(7,"3311311"),(9,"33313"),(8,"113113111")],
  [(7,"31333"),(9,"33313"),(8,"113113111"),(8,"3111331")],
  [(6,"1131331"),(7,"33331"),(9,"33313"),(8,"113113111")],
  [(7,"1131133"),(9,"33313"),(8,"113113111"),(8,"3111331")],
  [(6,"33331"),(7,"33331"),(9,"33313"),(8,"113113111")],
  [(7,"31333"),(9,"33313"),(8,"113113111"),(8,"3111331")],
  [(12,"33331"),(13,"33331"),(14,"3313111"),(15,"3113131")],
  [(11,"33331"),(12,"1133113"),(12,"3311131"),(11,"3311311")]][8*p.toNat+4*b.toNat+2*d.toNat+c.toNat]!

set_option maxHeartbeats 2000000 in
theorem checked (p b d c : Bool) : Five.check (state (result p c)) (codes p c)
    (proof p b d c) (n b d-3) (born b d >>> 3)=true := by
  decide +revert +kernel

theorem accept (h : readyIn x p b d y) (c : Bool) :
    Held (Recurrent.frame (set x c) 4) y (state (result p c)) := by
  obtain ⟨a,g⟩ := fed h c
  exact Five.run_all (qs:=codes p c) (ps:=proof p b d c) (guarded p c) a g (checked p b d c)

def turn (x : Row) : Row := fun i => run x 65 (i-27)

theorem aligned (x : Row) : Recurrent.frame (entry x) 4=turn x := by
  funext i
  have h : entry x=fun j => run x 13 (j-3) := by
    funext j
    change run x 13 (j+3-6)=_
    congr 1 <;> omega
  rw [h];unfold Recurrent.frame turn
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem output (h : readyIn x p b d y) : Held (turn x) y (state (op p b d)) := by
  have g := accept h (b || d)
  rw [actual h,aligned] at g
  exact g


end Rule30.Penta.Splice
