import Rule30.RecurrentTwin

/-!
Packed certificates for the first and second visits, and for
the NAND cell and its two later copies. Each certificate admits
an arbitrary setting of the sampled pair and an independent
change in the NAND cell.
-/
namespace Rule30.Recurrent.Twin
open Rule30.Packet Plan.Packed Routing Routing.Op Stride
open Couple (Pair both quiet)

def beginWord (c : Pair) (g : Bool) := join 1 19 (pack c).q (word (tag g))
def followWord (c : Pair) (g : Bool) := join 1 19 (pack c).r (evolve (beginWord c g) 13)
def extraWord (c : Pair) (g : Bool) := join 1 19 (extra c) (evolve (followWord c g) 13)
def block (c : Pair) (g : Bool) := join 1 855 (prior 45) (evolve (extraWord c g) 13)
def firstWord (c : Pair) (g : Bool) (w : Bool) (e : Pair) :=
  let p := early w e
  Dual.flip (Dual.flip (evolve (block c g) 8) 910 p.1) 916 p.2
def secondWord (c : Pair) (g : Bool) (w : Bool) (e : Pair) :=
  let p := late w e
  Dual.flip (Dual.flip (evolve (firstWord c g w e) 4) 910 p.1) 914 p.2
def answer (c : Pair) (g : Bool) (w : Bool) (e : Pair) (u : Bool) :=
  Dual.flip (evolve (secondWord c g w e) 14) 889 u

def widthA (g : Bool) := if g then 104 else 102
def widthB (g : Bool) := if g then 103 else 102
def widthX (g : Bool) := if g then 103 else 105
def widthC (g : Bool) := if g then 948 else 947
def widthD (g : Bool) := if g then 943 else 941
def widthE (g : Bool) := if g then 923 else 921

def scheduleA (g : Bool) := parse (if g then "13333" else "33313")
def scheduleB := parse "33331"
def scheduleX (g : Bool) := parse (if g then "33331" else "33313")
def scheduleC (g : Bool) := parse (if g then "1313" else "3311")
def scheduleD (g : Bool) := parse (if g then "31" else "13")
def scheduleE (g : Bool) := parse (if g then "333311" else "313133")

private theorem times (g : Bool) :
    elapsed (scheduleA g) = 13 ∧ elapsed (scheduleD g) = 4 ∧ elapsed (scheduleE g) = 14 ∧
    elapsed (scheduleX g) = 13 ∧ elapsed (scheduleC g) = 8 := by
  decide +revert +kernel

set_option maxRecDepth 5000 in
private theorem entry (c : Pair) (g : Bool) :
    checkSteps (evolve (beginWord c g) 13) (widthA g) 121 (beginWord c g) (scheduleA g) = true ∧
    checkSteps (evolve (followWord c g) 13) (widthB g) (19+widthA g)
      (followWord c g) scheduleB = true ∧
    checkSteps (evolve (extraWord c g) 13) (widthX g) (19+widthB g)
      (extraWord c g) (scheduleX g) = true ∧
    checkSteps (evolve (block c g) 8) (widthC g) (855+widthX g) (block c g) (scheduleC g) = true := by
  obtain ⟨j,k⟩ := c
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem exit (c : Pair) (g : Bool) (w : Bool) (e : Pair) :
    checkSteps (evolve (firstWord c g w e) 4) (widthD g) (widthC g)
      (firstWord c g w e) (scheduleD g) = true ∧
    checkSteps (evolve (secondWord c g w e) 14) (widthE g) (widthD g)
      (secondWord c g w e) (scheduleE g) = true := by
  obtain ⟨a,b⟩ := e
  obtain ⟨j,k⟩ := c
  decide +revert +kernel

variable {x y : Row} {c : Pair} {g : Bool}

theorem Start.begin (z : Start x y c g) :
    Has (Ruler.frame x 47) (-912) (widthC g) (evolve (block c g) 8) := by
  obtain ⟨p,q,r,h⟩ := open_tape x y c z.base
  obtain ⟨v,t,s,u⟩ := entry c g
  have a := sound (p.append z.data) v
  rw [(times g).1] at a
  have b : Has (Recurrent.turn x) 0 (widthA g) (evolve (beginWord c g) 13) := by
    intro i hi
    rw [a i hi,Recurrent.turn]
    congr 1
    omega
  have d := sound (q.append b) t
  rw [show elapsed scheduleB = 13 by decide] at d
  have f : Has (Recurrent.turn (Recurrent.turn x)) 0 (widthB g) (evolve (followWord c g) 13) := by
    intro i hi
    rw [d i hi,Recurrent.turn]
    congr 1
    omega
  have extraStep := sound (r.append f) s
  rw [(times g).2.2.2.1] at extraStep
  have k : Has (turn3 x) 0 (widthX g) (evolve (extraWord c g) 13) := by
    intro i hi
    rw [extraStep i hi,turn3,Recurrent.turn]
    congr 1
    omega
  have j : Has (turn3 x) (-855) 855 (prior 45) := by
    have r := before (x:=ground) (fun _ _ => rfl) 45 (by decide)
    intro i hi
    rw [h _ (by omega),Line.command_word 45 y _ (by omega) (by omega),r _ hi]
    rfl
  have l := sound (j.append k) u
  rw [(times g).2.2.2.2] at l
  intro i hi
  rw [l _ hi,Ruler.frame]
  unfold turn3 Recurrent.turn
  rw [translate,← run_add,translate,← run_add,translate,← run_add]
  congr 1
  omega

theorem Start.one (z : Start x y c g) (w : Bool) (e : Pair) :
    Has (first x w e) (-912) (widthC g) (firstWord c g w e) :=
  Dual.mark_bit (Dual.mark_bit z.begin 910 (early w e).1) 916 (early w e).2

theorem Start.two (z : Start x y c g) (w : Bool) (e : Pair) :
    Has (second x w e) (-912) (widthD g) (secondWord c g w e) := by
  have a := sound (z.one w e) (exit c g w e).1
  rw [(times g).2.1] at a
  have b : Has (Ruler.frame (first x w e) 4) (-912) (widthD g)
      (evolve (firstWord c g w e) 4) := by
    intro i hi
    rw [a _ hi,Ruler.frame]
    congr 1
    omega
  exact Dual.mark_bit (Dual.mark_bit b 910 (late w e).1) 914 (late w e).2

theorem Start.three (z : Start x y c g) (w : Bool) (e : Pair) (u : Bool) :
    Has (out x w e u) (-912) (widthE g) (answer c g w e u) := by
  have a := sound (z.two w e) (exit c g w e).2
  rw [(times g).2.2.1] at a
  have b : Has (Ruler.frame (second x w e) 14) (-912) (widthE g)
      (evolve (secondWord c g w e) 14) := by
    intro i hi
    rw [a _ hi,Ruler.frame]
    congr 1
    omega
  exact Dual.mark_bit b 889 u

end Rule30.Recurrent.Twin
