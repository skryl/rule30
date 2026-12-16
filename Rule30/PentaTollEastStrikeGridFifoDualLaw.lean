import Rule30.PentaTollEastStrikeGridFifoDualGate

/-! A timer-independent choice of the second pickup. The program
always executes both opportunities. The retained first bit routes
one of them into the packet and the other cannot change the reply. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

abbrev Policy := Block.Gate × Logic

inductive Instruction where
  | basic (i : Block.Instruction)
  | armSlot
  | collectSlot
  | popSlot (f : Logic)

def stage : Instruction → Row → Row
  | .basic i => Block.stage i
  | .armSlot => early
  | .collectSlot => late
  | .popSlot f => reduce f

theorem stagePins (c : Instruction) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (stage c x) (524288+n) (stage c y) := by
  cases c with
  | basic i => exact Block.stagePins i h
  | armSlot => exact earlyPins h
  | collectSlot => exact latePins h
  | popSlot f => exact reducePins f h

def controller : Controller Instruction := ⟨stage,fun c {_ _ _} h => stagePins c h⟩

/-- These three extra indices stand for arm, collect and pop.
The padding is used only to share Block's index arithmetic. -/
def pad (w : List Bool) := w++[false,false,false]
def span (w : List Bool) := Block.span (pad w)
def start (p w : List Bool) := Block.start p (pad w)
def index (p w : List Bool) := Block.index p (pad w)
def offset (p w : List Bool) := Block.offset p (pad w)
def first (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :=
  Admission.apply g.1 (pickup x (start p w j))
def low (p w : List Bool) (x : Row) (j : Nat) := pickup x (start p w j+w.length+1)
def high (p w : List Bool) (x : Row) (j : Nat) := pickup x (start p w j+w.length+2)
def reply (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :=
  if first p w g x j then high p w x j else low p w x j
def answer (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :=
  accept g.2 (first p w g x j) (reply p w g x j)
def live (p w : List Bool) (g : Policy) (x : Row) : Nat → Bool
  | 0 => p.any id
  | j+1 => live p w g x j && answer p w g x j
def opened (p w : List Bool) (g : Policy) (x : Row) (j : Nat) : Bit :=
  Block.select g.1 (live p w g x j) (pickup x (start p w j))
def result (p w : List Bool) (g : Policy) (x : Row) (j : Nat) : Bit :=
  second (opened p w g x j) (low p w x j) (high p w x j)

def response (p w : List Bool) (g : Policy) (x : Row) (j : Nat) : Bit :=
  decideBoth g.2 (opened p w g x j) (low p w x j) (high p w x j)

def schedule (w : List Bool) (g : Policy) (r : Nat) : Instruction :=
  if r≤w.length then .basic (Block.schedule w g.1 r)
  else if r=w.length+1 then .armSlot
  else if r=w.length+2 then .collectSlot
  else if r=w.length+3 then .popSlot g.2
  else .basic .finalSlot

def plan (p w : List Bool) (g : Policy) (k : Nat) : Instruction :=
  if k<p.length then .basic (.prefixSlot p[k+1]?) else schedule w g (offset p w k)
def supply (p w : List Bool) (g : Policy) := controller.supply (plan p w g)
def install (p w : List Bool) (g : Policy) :=
  controller.install (plan p w g) p.length (span w) (Append.state p 0)
def frame (p w : List Bool) (g : Policy) (x : Row) (j : Nat) : Nat → Quint.Label
  | 0 => Closed.packet (Write.pair (live p w g x j))
  | i+1 =>
    if i≤w.length then packet w[i]? (opened p w g x j)
    else if i=w.length+1 then buffer (opened p w g x j) (low p w x j)
    else if i=w.length+2 then packet (opened p w g x j) (result p w g x j)
    else packet none (response p w g x j)
def state (p w : List Bool) (g : Policy) (x : Row) (k : Nat) :=
  if k<p.length then Append.state p k else frame p w g x (index p w k) (offset p w k)
def event (p w : List Bool) (g : Policy) (x : Row) (k : Nat) :=
  if k<p.length then false else !live p w g x (index p w k)

variable {x y : Row} {p w : List Bool} {g : Policy} {k i j : Nat}

theorem width (w : List Bool) : span w=w.length+5 := by simp [span,Block.span,pad]

theorem repeats (p w : List Bool) (g : Policy) :
    Controller.Repeats (plan p w g) p.length (span w) := by
  refine ⟨by rw [width];omega,?_⟩
  intro k l
  rw [plan,plan,if_neg (by omega),if_neg (by omega),offset,Block.offset,Block.offset,
    show k+span w-p.length=k-p.length+span w by omega,span,Nat.add_mod_right]

theorem current (p : List Bool) (g : Policy) (x : Row) (j : Nat) (l : i<span w) :
    state p w g x (start p w j+i)=frame p w g x j i ∧
    plan p w g (start p w j+i)=schedule w g i ∧
    event p w g x (start p w j+i)=(!live p w g x j) := by
  have d : ¬start p w j+i<p.length := by unfold start Block.start;omega
  have a : index p w (start p w j+i)=j := (Block.divide p j l).1
  have b : offset p w (start p w j+i)=i := (Block.divide p j l).2
  rw [state,plan,event,if_neg d,if_neg d,if_neg d,a,b]
  exact ⟨rfl,rfl,rfl⟩

theorem initial (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :
    state p w g x (start p w j)=Closed.packet (Write.pair (live p w g x j)) :=
  (current p g x j (show 0<span w by rw [width];omega)).1

theorem before (w : List Bool) (g : Policy) (x : Row) (l : k≤p.length) :
    state p w g x k=Append.state p k := by
  by_cases d : k<p.length
  · rw [state,if_pos d]
  have a := initial p w g x 0
  rw [show start p w 0=k by unfold start Block.start;rw [Nat.mul_zero];omega,live] at a
  rw [a,Append.state,dif_neg d,Append.complete (by omega),Nat.sub_eq_zero_of_le l,Write.first]

theorem dispatch (r : Nat → Bool) (n : Nat) (b : Bool) :
    (if b then r (n+2) else r (n+1))=r (n+1+b.toNat) := by cases b <;> rfl

theorem chosen (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :
    reply p w g x j=pickup x (start p w j+w.length+1+(first p w g x j).toNat) := by
  exact dispatch (pickup x) (start p w j+w.length) (first p w g x j)

theorem valid (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :
    (opened p w g x j).isNone=(!live p w g x j) ∧
    (result p w g x j).isNone=(!live p w g x j) ∧
    (response p w g x j).isNone=(!live p w g x j) ∧
    (response p w g x j).getD false=live p w g x (j+1) := by
  rw [result,second,response,decideBoth,opened,Block.select,live,answer,reply,first]
  cases live p w g x j <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem writeStep (h : Held (run x (524288*(start p w j+i))) (stage (schedule w g i) y)
    (frame p w g x j i)) (d : i≤w.length) :
    Write.Round (run x (524288*(start p w j+i))) y (frame p w g x j (i+1)) (!live p w g x j) := by
  rw [schedule,if_pos d,stage] at h
  rw [frame,if_pos d]
  cases i with
  | zero =>
    rw [Block.schedule,Block.stage,frame] at h
    rw [opened,pickup,run_add]
    exact Block.beginBlock _ _ _ h
  | succ i =>
    have l : i<w.length := d
    rw [Block.schedule,if_pos l,Block.stage,frame,if_pos (by omega),List.getElem?_eq_getElem l] at h
    rw [←(valid _ _ _ _ _).1]
    exact Block.shift _ _ _ _ h

theorem chooseStep (h : Held (run x (524288*(start p w j+i))) (stage (schedule w g i) y)
    (frame p w g x j i)) (d : w.length<i) (l : i<w.length+4) :
    Write.Round (run x (524288*(start p w j+i))) y (frame p w g x j (i+1)) (!live p w g x j) := by
  rw [schedule,if_neg (by omega)] at h
  rw [←(valid _ _ _ _ _).1]
  by_cases a : i=w.length+1
  · subst i
    rw [if_pos rfl,stage,frame,if_pos (by omega),List.getElem?_eq_none (by omega)] at h
    rw [frame,if_neg (by omega),if_pos rfl,low,pickup,run_add,Nat.add_assoc]
    exact arm _ h
  rw [if_neg a] at h
  by_cases b : i=w.length+2
  · subst i
    rw [if_pos rfl,stage,frame,if_neg (by omega),if_pos rfl] at h
    rw [frame,if_neg (by omega),if_neg (by omega),if_pos rfl,result,high,pickup,run_add,Nat.add_assoc]
    exact collect _ _ h
  have e : i=w.length+3 := by omega
  subst i
  rw [if_neg b,if_pos rfl,stage,frame,if_neg (by omega),if_neg (by omega),if_pos rfl,result] at h
  rw [frame,if_neg (by omega),if_neg (by omega),if_neg (by omega),response]
  exact combine _ _ _ _ h

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
