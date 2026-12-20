import Rule30.BobbinLogicReturnCallsAgesDirectTransport

/-! The last word of one active direct controller supplies all
last words and both words of all echo controllers, up to equivalence
after a single sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open HiddenTile.Ivy.Fifo (Word)
open Tail (Program rule)
open Action (below)
set_option Elab.async false
set_option maxRecDepth 12000

def successor (i : Digit) (s x : Tape) := image (below (spell i x) s)

theorem successor_eq {s t a b : Tape} {i : Digit} (h : SendsTo s a t b) (m : root a=i) :
    successor i s (image a)=image b :=
  (((rewriteAs m).under s).thenEq h.2).value

def lastStep (w : Bool → Word) (b : Bool) :=
  successor 3 (Tail.Direct.passive (some b) (Tail.Direct.cost w) (w b).length)

def merge (w : Bool → Word) :=
  successor 3 (Tail.Direct.passive none (Tail.Direct.cost w) (w true).length)

variable {c t : Program} {e : Bool} {w : Bool → Word} {f : Bool → Program}

theorem step_eq (h : Valid e w c f t) (b : Bool) :
    lastStep w b (image c.last)=image (f b).last :=
  successor_eq (h (some b)).2 (format h).2

theorem merge_eq (h : Valid false w c f t) (a : Format t) :
    merge w (image c.last)=mix t := by
  have r := successor_eq (h none).2 (format h).2
  change merge w (image c.last)=image (t.middle++t.last) at r
  rw [r,image,joined a]

variable {p : CTS.Program} {d : Tail.Direct.Plan p} {j : Fin p.size}

def seed (d : Tail.Direct.Plan p) (j : Fin p.size) := image (d.active j true).last

def lastAt (j : Fin p.size) (z : Tape) (i : Fin p.size) (e : Bool) :=
  Seed.route (p:=p) (Tail.advance p j) i (fun k => lastStep (rule (p.rules k)) false)
    (lastStep (rule (p.rules j)) (!e) z)

theorem last_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) (e : Bool) :
    lastAt (p:=p) j (seed d j) i e=image (d.active i e).last := by
  have a := step_eq ((h j).2 true) (!e)
  have r : Seed.following p j true (!e)=e := by
    cases e <;> simp [Seed.following,rule,ne]
  rw [r] at a
  rw [lastAt,seed,a]
  apply Seed.reaches (g:=fun k => image (d.active k e).last)
  intro k
  have m := step_eq ((h k).2 e) false
  simpa only [Seed.following,rule,Bool.false_eq_true,if_false,List.isEmpty_nil,
    Bool.and_true] using m

def moving (j : Fin p.size) (z : Tape) (i : Fin p.size) :=
  unpack (merge (rule (p.rules i)) (lastAt (p:=p) j z i false))

theorem moving_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) :
    moving (p:=p) j (seed d j) i=normalized (d.moving i) := by
  rw [moving,last_eq h ne,merge_eq ((h i).2 false) (format (h i).1),unpacked (h i).1]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
