import Rule30.PentaTollSwiftBootSoloBounceMeasured

/-! Restart the reflected station directly from the eight packet cells.
No acquisition history is needed. The western side and the packet are
restored in place after two turns whenever the intervening pickup is high.
Their restored data bit is the second raw pickup. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

abbrev p := station true
def code (b : Bool) := Five.packet (Key.burst.addr (false,b))
def make (y : Row) (b : Bool) (e : Row) : Row := fun i =>
  if i<0 then y i else if i<8 then (code b).testBit i.toNat else e i
def row (b : Bool) (e : Row) := make p.tape b e
def finite (n : Nat) (b : Bool) (e : Row) := make (p.prepare n) b e
def tail (x : Row) := run x 69193
def read (x : Row) := tail x 220
def ready (x : Row) (b : Bool) :=
  Five.Held x p.tape (Key.burst.addr (false,b))

variable {x : Row} {b : Bool}

theorem start (b : Bool) (e : Row) : ready (row b e) b := by
  constructor
  · intro i h;rw [row,make,if_pos h]
  intro i h
  rw [row,make,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  rfl

theorem copy (h : ready x b) (i : Int) (l : i<8) (e : Row) : x i=row b e i := by
  rw [row,make]
  split
  · exact h.base _ (by omega)
  have f := h.data i.toNat (by omega)
  rw [show (0:Int)+i.toNat=i by omega] at f
  exact f.symm

theorem full (h : ready x b) : x=row b x := by
  funext i
  by_cases g : i<8
  · exact copy h i g x
  rw [row,make,if_neg (by omega),if_neg g]

theorem held (h : ready x b) : Five.Held x (p.join p.tape) (Key.burst.addr (false,b)) :=
  ⟨h.base.trans p.steady,h.data⟩

theorem emit (h : ready x b) :
    run x 1 3=b ∧ run x 3 4=false ∧ run x 3 3=b := by
  have r : Five.Held x (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (gate (Eye.flight p.tape))))
      (Key.burst.addr (false,b)) := held h
  rw [Key.list,Five.Device.tape_append] at r
  exact meter r

theorem firstBoard (h : ready x b) :
    tail x=Attach.board p.tape true (Attach.east (tail x)) := by
  have a := Key.burst.carries p.destination (false,b) (y:=gate (Eye.flight p.tape)) (held h)
  have e := egress (y:=Eye.flight p.tape) a
  rw [Rule30.Penta.Toll.more] at e
  exact Attach.landed e

theorem common {z : Row} {d : Bool} (h : ready x b) (g : ready z d)
    (r : read x=read z) (i : Int) (l : i≤220) : tail x i=tail z i := by
  by_cases a : i=220
  · subst i;exact r
  rw [firstBoard h,firstBoard g]
  simp only [Attach.board,if_pos (show i<220 by omega)]

def second (x : Row) := run x 138730 220

theorem recover (h : ready x b) (m : read x=true) :
    ready (run x 139074) (second x) := by
  have s := p.step true (Attach.east (tail x))
  dsimp only at s
  rw [←firstBoard h,tail,←run_add] at s
  have v : Attach.east (run x 69193) 0=true := m
  rw [v] at s
  have f := warm p.tape false (Attach.east (run x 138730))
  change run x 138730=Attach.board p.tape false (Attach.east (run x 138730)) at s
  rw [←s,←run_add] at f
  have z (y : Row) (c : Bool) (v : Five.Held y p.tape (Eye.state false c)) : ready y c := v
  rw [show 138730+344=139074 by decide,show Attach.east (run x 138730) 0=second x from rfl] at f
  exact z _ _ f

theorem again (h : ready x b) (m : read x=true) :
    run x 139074=row (second x) (run x 139074) ∧
      run x 139075 3=second x ∧ run x 139077 4=false ∧ run x 139077 3=second x := by
  have a := recover h m
  have e := emit a
  rw [←run_add,←run_add] at e
  exact ⟨full a,e⟩

theorem agrees (n : Nat) (b : Bool) (e : Row) (t : Nat) (i : Int)
    (l : -(69537: Int)*n+t≤i) : run (finite n b e) t i=run (row b e) t i := by
  apply cone (a:=-(69537: Int)*n) _ t _ l
  intro j g
  rw [finite,row,make,make]
  split
  · exact (p.pins n j (by omega) (by omega)).symm
  rfl

theorem short (b : Bool) (e : Row) :
    read (finite 2 b e)=read (row b e) ∧ second (finite 2 b e)=second (row b e) :=
  ⟨agrees 2 b e 69193 220 (by omega),agrees 2 b e 138730 220 (by omega)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
