import Rule30.RecurrentCoupleClock

/-!
The target Z is XORed with the NAND of the incoming control C
and the previous gate G. Four ticks after the first visit the C
cell contains the equality test of the two bits and G is copied.
This preserves the NAND. CZ = 10 uses the recurring background.
-/
namespace Rule30.Recurrent.Twin
open Rule30.Packet Plan.Packed Routing Routing.Op Stride
open Couple (Pair both quiet)

def pack (c : Pair) : Dual.Words :=
  if c.1 then
    if c.2 then ⟨366640,10,172636,10⟩ else ⟨280326,12,280326,12⟩
  else
    if c.2 then ⟨403555,11,458662,10⟩ else ⟨393736,12,190687,10⟩

def extra (c : Pair) := if !c.1 && c.2 then 280327 else 280326
def third (c : Pair) := Op.mk 13 19 (extra c) (if !c.1 && c.2 then 11 else 12)
def packet (c : Pair) (y : Row) :=
  (pack c).head.load ((pack c).follow.load ((third c).load (Line.clock 45 y)))

def tag (g : Bool) : Phase := if g then 0 else 4
def Start (x y : Row) (c : Pair) (g : Bool) := Line.At x (packet c y) (tag g)

def law (p : Pair) := !(p.1 && p.2)
def revise (p : Pair) : Pair := (!(p.1 ^^ p.2),p.2)
def source (w : Bool) (c : Pair) (g : Bool) : Pair := if w then revise (c.1,g) else (c.1,g)

def stage (w : Bool) : Nat := if w then 51 else 47
def snd (w : Bool) : Int := if w then 2 else 4
def report (w : Bool) : Int := if w then -54 else -48

def stored (x : Row) (w : Bool) : Pair := (x (-2),x (snd w))
def mark (x : Row) (w : Bool) (e : Pair) :=
  Dual.mark (Dual.mark x (-2) e.1) (snd w) e.2
def early (w : Bool) (e : Pair) := if w then quiet else e
def late (w : Bool) (e : Pair) := if w then e else quiet
def first (x : Row) (w : Bool) (e : Pair) :=
  mark (Ruler.frame x 47) false (early w e)
def second (x : Row) (w : Bool) (e : Pair) :=
  mark (Ruler.frame (first x w e) 4) true (late w e)
def out (x : Row) (w : Bool) (e : Pair) (u : Bool) :=
  Dual.mark (Ruler.frame (second x w e) 14) (-23) u
def settled (z : Row) : Row := fun i => Ruler.frame z 559 (i-912)

def current (w : Bool) (c : Pair) (g : Bool) (e : Pair) := both (source w c g) e
def sent (w : Bool) (c : Pair) (g : Bool) (e : Pair) (u : Bool) := (c.2 ^^ law (current w c g e)) ^^ u

theorem same (p : Pair) : law (revise p) = law p := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem tag_correct (w : Bool) (c : Pair) (g : Bool) : law (source w c g) = !(c.1 && g) := by
  cases w
  · rfl
  · exact same _

theorem sample (x : Row) (w : Bool) (e : Pair) :
    stored (mark x w e) w = both (stored x w) e := by
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> cases w <;> simp [stored,mark,Dual.mark,snd,toggle,both]

theorem quiet_mark (x : Row) (w : Bool) : mark x w quiet = x := rfl

theorem unedited (x : Row) (w : Bool) :
    out x w quiet false = Ruler.frame x 65 := by
  have a : early w quiet = quiet := by cases w <;> rfl
  have b : late w quiet = quiet := by cases w <;> rfl
  rw [out,second,first,a,b,quiet_mark,quiet_mark,← Ruler.add,← Ruler.add]
  rfl

theorem settling (x : Row) : settled (Ruler.frame x 65) = frame x 48 := by
  funext j
  rw [settled,← Ruler.add,Ruler.frame,frame]
  congr 1
  omega

private theorem safe0 : (Op.mk 13 19 393736 12).Safe := by constructor <;> decide +kernel
private theorem safe1 : (Op.mk 13 19 190687 10).Safe := by constructor <;> decide +kernel

private theorem safe2 : (Op.mk 13 19 403555 11).Safe := by constructor <;> decide +kernel
private theorem safe3 : (Op.mk 13 19 458662 10).Safe := by constructor <;> decide +kernel
private theorem safe4 : (Op.mk 13 19 366640 10).Safe := by constructor <;> decide +kernel
private theorem safe5 : (Op.mk 13 19 172636 10).Safe := by constructor <;> decide +kernel
private theorem safe6 : (Op.mk 13 19 280327 11).Safe := by constructor <;> decide +kernel

theorem valid (c : Pair) : (pack c).Valid ∧ (third c).Safe := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b
  · exact ⟨⟨safe0,safe1⟩,safe⟩
  · exact ⟨⟨safe2,safe3⟩,safe6⟩
  · exact ⟨⟨safe,safe⟩,safe⟩
  · exact ⟨⟨safe4,safe5⟩,safe⟩

def turn3 (x : Row) := Recurrent.turn (Recurrent.turn (Recurrent.turn x))

theorem open_tape (x y : Row) (c : Pair) (h : LeftEq x (packet c y)) :
    Has x (-19) 19 (pack c).q ∧ Has (Recurrent.turn x) (-19) 19 (pack c).r ∧
    Has (Recurrent.turn (Recurrent.turn x)) (-19) 19 (extra c) ∧
    LeftEq (turn3 x) (Line.clock 45 y) := by
  obtain ⟨p,u⟩ := readied (valid c).1.1 h
  have a : LeftEq (Recurrent.turn x) ((pack c).follow.load ((third c).load (Line.clock 45 y))) := by
    intro j hj
    have f := u j hj
    change run x 13 (j+13-19) = _ at f
    rwa [Recurrent.turn,show j-6=j+13-19 by omega]
  obtain ⟨q,b⟩ := readied (valid c).1.2 a
  have v : LeftEq (Recurrent.turn (Recurrent.turn x)) ((third c).load (Line.clock 45 y)) := by
    intro j hj
    have f := b j hj
    change run (Recurrent.turn x) 13 (j+13-19) = _ at f
    rwa [Recurrent.turn,show j-6=j+13-19 by omega]
  obtain ⟨r,k⟩ := readied (valid c).2 v
  refine ⟨p,q,r,?_⟩
  intro j hj
  have f := k j hj
  change run (Recurrent.turn (Recurrent.turn x)) 13 (j+13-19) = _ at f
  rwa [turn3,Recurrent.turn,show j-6=j+13-19 by omega]

theorem tape (c : Pair) (y : Row) (n : Nat) (h : Line.Tail y n) :
    Line.Tail (packet c y) (n+48) :=
  Line.op_tail (Line.op_tail (Line.op_tail (Line.clock_tail h 45) (valid c).2)
      (valid c).1.2) (valid c).1.1

theorem field (x y : Row) (c : Pair) (g : Bool) (h : Start x y c g) :
    x (-2) = !c.1 := by
  have a : (pack c).q.testBit 17 = !c.1 := by obtain ⟨a,b⟩ := c;cases a <;> cases b <;> decide +kernel
  rw [(open_tape x y c h.base).1 17 (by decide)] at a
  exact a

theorem harmless (x : Row) (w : Bool) (e : Pair) (i : Int) (hi : i < -2) :
    mark x w e i = x i := by
  have a : -2 < snd w := by cases w <;> decide
  obtain ⟨r,s⟩ := e
  cases r <;> cases s <;> simp [mark,Dual.mark,toggle,show i ≠ -2 by omega,
    show i ≠ snd w by omega]

theorem safe_path (x : Row) (w : Bool) (e : Pair) (u : Bool) (i : Int) (hi : i < -95) :
    out x w e u i = Ruler.frame x 65 i := by
  rw [out,show Dual.mark (Ruler.frame (second x w e) 14) (-23) u i =
    Ruler.frame (second x w e) 14 i by
      cases u
      · rfl
      · exact if_neg (by omega : i ≠ -23)]
  rw [show (65:Nat)=51+14 by rfl,Ruler.add]
  unfold Ruler.frame
  apply light_cone
  intro j _ hj
  rw [second,harmless _ _ _ _ (by omega),show (51:Nat)=47+4 by rfl,
    show run x (47+4) (j+↑(51:Nat)) = Ruler.frame (Ruler.frame x 47) 4 j by
      rw [← Ruler.add];rfl]
  unfold Ruler.frame
  apply light_cone
  intro k _ hk
  exact harmless _ _ _ _ (by omega)

variable {x y : Row} {c : Pair} {g : Bool}

theorem Start.left (z : Start x y c g) (w : Bool) (e : Pair) (u : Bool) :
    LeftEq (settled (out x w e u)) y := by
  have pass := (open_tape x y c z.base).2.2.2
  rw [show (45:Nat)=2+43 by decide,Line.clock_add] at pass
  have a := Line.clock_read pass
  let v : Row := fun i => out x w e u (i-95)
  have b : LeftEq v (Line.clock 43 y) := by
    intro j hj
    rw [← a _ hj]
    unfold v
    rw [safe_path _ _ _ _ _ (by omega)]
    unfold Ruler.frame frame turn3 Recurrent.turn
    rw [translate,← run_add,translate,← run_add,translate,← run_add]
    congr 1
    omega
  have eq : settled (out x w e u) = frame v 43 := by
    funext i
    unfold settled Ruler.frame frame v
    rw [translate]
    congr 1
    omega
  rw [eq]
  exact Line.clock_read b

end Rule30.Recurrent.Twin
