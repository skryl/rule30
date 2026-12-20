import Rule30.TrackSpoolSpindleWatchShadow

/-!
Concatenate any finite list of stages. A reference with cold input
prepares each subsequent strip uniformly over all active operands.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Ruler (frame)
open StripPlan (Part)
open Plan.Packed (pack pack_bit pack_lt)
set_option maxRecDepth 5000
set_option maxHeartbeats 5500000

def Entry (x : Row) (j : Int) (b : Bool) :=
  X x j b ∨ (b=true ∧ ∀i,j≤i → x i=false)

def block (c : Stage) : Part :=
  ⟨c.width,c.ticks,pack (fun i => c.pack (fun _ => false) (c.width-1-i)) c.width,
    by unfold Stage.width Stage.pitch Stage.size Stage.ticks Stage.cycles time;omega,pack_lt _ _⟩

def width (cs : List Stage) := StripPlan.width (cs.map block)
def ticks : List Stage → Nat
  | [] => 0
  | c::cs => c.ticks+ticks cs
def applyAll (b : Bool) (cs : List Stage) := cs.foldl (fun v c => c.eval v) b
theorem append (b : Bool) (c : Stage) (cs : List Stage) :
    applyAll b (c::cs)=applyAll (c.eval b) cs := rfl

def Walk (x : Row) (j : Int) (b : Bool) : List Stage → Prop
  | [] => X x j b
  | c::cs => Mounted x j b c ∧ Walk (frame x c.ticks) (j-↑c.width) (c.eval b) cs

def tape (x : Row) (j : Int) (cs : List Stage) := StripPlan.Ready x j (cs.map block)

variable {x y : Row} {j : Int} {c : Stage} {cs : List Stage} {b d : Bool} {ps : List Part}

theorem installedBlock (h : StripPlan.Ready x j (block c::ps)) : Program x j c := by
  intro i l
  have r := h i (by change i<c.width+_;omega)
  rw [StripPlan.bits,StripPlan.before,if_pos (show i<(block c).width from l)] at r
  change x _=(pack (fun r => c.pack (fun _ => false) (c.width-1-r)) c.width).testBit
    (c.width-1-i) at r
  rw [pack_bit,decide_eq_true (by omega),Bool.true_and,show c.width-1-(c.width-1-i)=i by omega] at r
  exact r

theorem Entry.ready (e : Entry x j b) (s : Program x j c) :
    Ready x (c.port j) c.resident (c.signal b) c.cycles := by
  rcases e with z | ⟨rfl,l⟩
  · exact (s.mount z).ready
  exact s.shadow l

theorem beginBlock (h : StripPlan.Ready x j (block c::ps)) (e : Entry x j b) :
    X (frame x c.ticks) (j-↑c.width) (c.eval b) ∧
    StripPlan.Ready (frame x c.ticks) (j-↑c.width) ps := by
  let y : Row := fun i => if i<j then x i else false
  have u : StripPlan.Ready y j (block c::ps) := by
    intro i l
    rw [show y (j-1-↑i)=_ from if_pos (by omega)]
    exact h _ l
  have z : ∀i,j≤i → y i=false := fun _ l => if_neg (by omega)
  have f := e.ready (installedBlock h)
  have m := f.agree ((installedBlock u).shadow z)
    (fun _ l => (if_pos (by rw [Stage.atPort] at l;omega)).symm)
  rw [Stage.atPort] at m
  have g := f.emit
  rw [Stage.atPort] at g
  refine ⟨g,?_⟩
  intro i l
  rw [Stage.ticks,m _ (by omega)]
  exact u.again (fun _ _ => z _ (by omega)) _ l

theorem walk (z : X x j b) (h : tape x j cs) : Walk x j b cs := by
  induction cs generalizing x j b with
  | nil => exact z
  | cons c cs ih =>
    have f := beginBlock (c:=c) (ps:=cs.map block) h (Or.inl z)
    exact ⟨(installedBlock (c:=c) (ps:=cs.map block) h).mount z,ih f.1 f.2⟩

theorem played (z : X x j b) (h : tape x j cs) :
    X (frame x (ticks cs)) (j-↑(width cs)) (applyAll b cs) := by
  induction cs generalizing x j b with
  | nil =>
    change X (frame x 0) (j-↑(0:Nat)) b
    rw [Ruler.origin,Int.natCast_zero,Int.sub_zero]
    exact z
  | cons c cs ih =>
    have f := beginBlock (c:=c) (ps:=cs.map block) h (Or.inl z)
    rw [ticks,Ruler.add,show j-↑(width (c::cs))=j-↑c.width-↑(width cs) by
      change j-↑(c.width+width cs:Nat)=_;omega,append]
    exact ih f.1 f.2

theorem both (z : Entry x j b) (u : Entry y j d) (h : tape x j cs) (g : tape y j cs)
    (p : ∀i,i<j → x i=y i) :
    ∀i,i<j-↑(width cs) → frame x (ticks cs) i=frame y (ticks cs) i := by
  induction cs generalizing x y j b d with
  | nil =>
    intro i l
    rw [ticks,Ruler.origin,Ruler.origin]
    exact p _ (by omega)
  | cons c cs ih =>
    have f := beginBlock (c:=c) (ps:=cs.map block) h z
    have t := beginBlock (c:=c) (ps:=cs.map block) g u
    have a := z.ready (installedBlock (c:=c) (ps:=cs.map block) h)
    have r := u.ready (installedBlock (c:=c) (ps:=cs.map block) g)
    have m := a.agree r (fun _ l => p _ (by rw [Stage.atPort] at l;omega))
    rw [Stage.atPort] at m
    rw [ticks,Ruler.add,Ruler.add y,show j-↑(width (c::cs))=j-↑c.width-↑(width cs) by
      change j-↑(c.width+width cs:Nat)=_;omega]
    exact ih (Or.inl f.1) (Or.inl t.1) f.2 t.2 m

end Rule30.TrackSpool.Spindle.Watch
