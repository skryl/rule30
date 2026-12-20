import Rule30.GridRevisitClockRailCapGate

/-!
A finite program for the two-record add, subtract and hold counter
passes its live result directly to the homogeneous rail. The western
stock is fixed even for programs with different intermediate counts.
One last hold selects an enable bit independently of the result.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

abbrev Cmd := Bool × Bool
def step (i : Nat) (c : Cmd) := i+c.1.toNat+c.2.toNat-1
def legal (i : Nat) (c : Cmd) := 1≤i+c.1.toNat+c.2.toNat
def value : Nat → List Cmd → Nat
  | i, [] => i
  | i, c::w => value (step i c) w
def Safe : Nat → List Cmd → Prop
  | _, [] => True
  | i, c::w => legal i c ∧ Safe (step i c) w

def line (c : Cmd) (s : Tape) := segment c.1 (segment c.2 s)
def tape (b : Bool) : List Cmd → Tape
  | [] => line (!b,b) Race.tail
  | c::w => line c (tape b w)

def ticks (m : Nat) := 1275*(m+1)
def width (m : Nat) := 1816*(m+1)
def delay (m : Nat) := 4+ticks m
def length (m : Nat) := 22+width m

variable {x s : Tape} {i n : Nat} {a b : Bool} {w : List Cmd}

theorem stable : Repeat.unscan pulse Race.tail=Race.tail := material 15 (by decide)

theorem locked (b : Bool) (w : List Cmd) : Repeat.unscan pulse (tape b w)=tape b w := by
  induction w with
  | nil => rw [tape,line,Guard.Stable.segmentStable,Guard.Stable.segmentStable,stable]
  | cons c w ih => rw [tape,line,Guard.Stable.segmentStable,Guard.Stable.segmentStable,ih]

theorem fixed (h : Repeat.unscan pulse s=s) (b v : Bool) :
    segment b s=Guard.order b v s := by
  have g : Repeat.unscan pulse (Rec.concat minus 713 s)=Rec.concat minus 713 s := by
    unfold minus
    rw [Guard.Stable.preserve Guard.Stable.base,h]
  rw [Guard.order,Guard.load,Guard.tail,Guard.pad,Guard.pad,Guard.Stable.repeatable h,
    show minusBits.testBit=minus by rfl,Guard.Stable.repeatable g]
  rfl

theorem physical (h : Repeat.unscan pulse s=s) (c : Cmd) :
    line c s=Guard.pairLoad c.1 c.2 s := by
  have e : Repeat.unscan pulse (segment c.2 s)=segment c.2 s := by
    rw [Guard.Stable.segmentStable,h]
  rw [line,fixed e _ false,fixed h _ true]
  rfl

theorem execute (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=tape b w) (g : Safe i w) :
    Post (steps x (ticks w.length)) (n+width w.length) (value i w) b := by
  induction w generalizing x n a i with
  | nil =>
    have z : Guard.valid i (!b) b ∧ Guard.updated i (!b) b=i := by
      cases b <;> simp [Guard.valid,Guard.updated] <;> omega
    rw [tape,physical stable] at d
    have p := Guard.write hn h d z.1
    rw [z.2] at p
    exact ⟨by omega,p⟩
  | cons c w ih =>
    rw [Safe] at g
    rw [tape,physical (locked _ _)] at d
    obtain ⟨u,v⟩ := Guard.write hn h d g.1
    rw [List.length_cons,value,show ticks (w.length+1)=1275+ticks w.length by unfold ticks;omega,
      show n+width (w.length+1)=n+1816+width w.length by unfold width;omega,steps_add]
    exact ih (by omega) u v g.2

theorem pass (b : Bool) (s : Tape) :
    drop (Repeat.unscan (pulse.take 4) (segment b s)) 908=Repeat.unscan (pulse.take 4) s := by
  rw [Guard.Stable.segment,minus,Guard.Stable.unpack (Guard.Stable.part (Guard.Stable.guard b) 4),
    Guard.Stable.unpack (Guard.Stable.part Guard.Stable.base 4),
    show 908=195+713 by decide,Rec.split,Rec.tail,Rec.tail]

theorem end_of_tape (w : List Cmd) (b : Bool) :
    drop (Repeat.unscan (pulse.take 4) (tape b w)) (width w.length)=idle 11 := by
  induction w with
  | nil =>
    rw [tape,line,show width ([] : List Cmd).length=908+908 by decide,Rec.split,pass,pass]
    exact material 4 (by decide)
  | cons c w ih =>
    rw [tape,line,List.length_cons,
      show width (w.length+1)=908+908+width w.length by unfold width;omega,
      Rec.split,Rec.split,pass,pass,ih]

def board (s : Nat) (w : List Cmd) (b : Bool) : Row := fun j =>
  if j≤(↑s:Int)-3 then Renew.adapter .flip (tape b w) (↑s-3-j).toNat else false

theorem installed (s : Nat) (w : List Cmd) (b : Bool) (r : Nat) :
    drop (snapshot (board s w b) (s+r)) (r+3)=Renew.adapter .flip (tape b w) := by
  funext i
  rw [drop,snapshot,board,if_pos (by omega),
    show (↑s-3-(↑(s+r:Nat)-↑(r+3+i:Nat)):Int).toNat=i by omega]

theorem delivers (s : Nat) (b : Bool) (g : Safe 0 w) :
    Cap.Line (board s w b) s (length w.length) (delay w.length) 11 (value 0 w) b := by
  have a (r : Nat) : drop (snapshot (board s w b) (s+r)) (r+length w.length)=idle 11 := by
    rw [show r+length w.length=r+3+19+width w.length by unfold length;omega,Rec.split,
      Rec.split,installed,Renew.adapter,Rec.tail,end_of_tape]
  refine ⟨⟨?_,11,a⟩,a⟩
  intro r
  obtain ⟨u,v⟩ := Renew.release (n:=r+2) (by omega) (installed s w b r)
  rw [delay,steps_add,show r+length w.length=r+2+20+width w.length by unfold length;omega]
  exact execute (i:=0) (by omega) u v g

end Rule30.Grid.Revisit.ClockRail.Machine
