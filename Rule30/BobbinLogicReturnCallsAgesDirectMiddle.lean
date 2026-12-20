import Rule30.BobbinLogicReturnCallsAgesDirectLast

/-! Echo termination returns a joined active pair. Its known last
word fixes the middle. The first push after an empty pending stack
then fixes all the remaining middle words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open HiddenTile.Ivy.Fifo (Word)
open Tail (Program rule)
set_option Elab.async false
set_option maxRecDepth 12000

def middleStep (w : Bool → Word) (b : Bool) (x : Tape) :=
  Seed.trim (Tail.value (w b).reverse)
    (successor 1 (Tail.Direct.output (some b) (Tail.Direct.cost w)) x)

theorem stepMiddle {c t : Program} {e : Bool} {w : Bool → Word} {f : Bool → Program}
    (h : Valid e w c f t) (b : Bool) (a : Format (f b)) :
    middleStep w b (image c.middle)=image (f b).middle := by
  have r := successor_eq (h (some b)).1 (format h).1
  let n := Tail.value (w b).reverse
  change successor 1 (Tail.Direct.output (some b) (Tail.Direct.cost w)) (image c.middle)=
    image ((f b).middle++Reel.ticks 2 n) at r
  rw [middleStep,r,appends a.1]
  have l := Seed.trim_append (image (f b).middle) (Reel.ticks 2 n)
  rw [Reel.ticks_size] at l
  exact l

variable {p : CTS.Program} {d : Tail.Direct.Plan p} {j : Fin p.size}

def emptyAt (j : Fin p.size) (z : Tape) (i : Fin p.size) :=
  let t := (moving (p:=p) j z i).last
  Seed.trim (lastAt (p:=p) j z i true).length (merge Tail.echo t)

theorem empty_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) :
    emptyAt (p:=p) j (seed d j) i=image (d.active i true).middle := by
  have r := merge_eq (echoValid (h i).1) (format ((h i).2 true))
  rw [emptyAt,moving_eq h ne,last_eq h ne,normalized,r,mix]
  have l := Seed.trim_append (image (d.active i true).middle)
    (Normal.move 1 (image (d.active i true).last))
  rw [Normal.move,List.length_map] at l
  exact l

theorem movesMiddle (h : Closed d) (i : Fin p.size) (e b : Bool) :
    middleStep (rule (p.rules i)) b (image (d.active i e).middle)=
      image (d.active (Tail.advance p i) (Seed.following p i e b)).middle :=
  stepMiddle ((h i).2 e) b (format ((h (Tail.advance p i)).2 _))

def middleAt (j : Fin p.size) (z : Tape) (i : Fin p.size) (e : Bool) :=
  if e then emptyAt (p:=p) j z i else
    Seed.route (p:=p) (Tail.advance p j) i (fun k => middleStep (rule (p.rules k)) false)
      (middleStep (rule (p.rules j)) true (emptyAt (p:=p) j z j))

theorem middle_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) (e : Bool) :
    middleAt (p:=p) j (seed d j) i e=image (d.active i e).middle := by
  cases e
  · rw [middleAt,if_neg (by decide),empty_eq h ne,movesMiddle h,
      show Seed.following p j true true=false by simp [Seed.following,rule,ne]]
    apply Seed.reaches (g:=fun k => image (d.active k false).middle)
    intro k
    have a := movesMiddle h k false false
    simpa only [Seed.following,Bool.false_and] using a
  exact empty_eq h ne i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
