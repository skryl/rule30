import Rule30.Reflect

/-!
Each instruction sends the register right, turns it and returns to
the same site. Both the excursion distance and gate are programmable.
-/
namespace Rule30.Reflect
open Motion ReturnMemory
open FastReturn (rail glide shoulder)

structure Cmd where
  gate : Gate
  radius : Nat

def Cmd.outward (c : Cmd) := 15+6*c.radius

def Cmd.clock (c : Cmd) := c.gate.script.length+10*c.outward+20

def Cmd.ticks (c : Cmd) := c.clock+10*c.radius

def Cmd.act (c : Cmd) (b : Bool) := c.gate.result b

def Cmd.load (c : Cmd) (y : Tape) :=
  c.gate.load (route (rail y c.radius) c.outward 0)

def program (y : Tape) : List Cmd → Tape
  | [] => y
  | c::u => c.load (program y u)

def duration : List Cmd → Nat
  | [] => 0
  | c::u => c.ticks+duration u

def answer : List Cmd → Bool → Bool
  | [],b => b
  | c::u,b => answer u (c.act b)

structure Live (x : Row) (j : Int) (b : Bool) (y : Tape) : Prop where
  left : Left x j y
  data : In x j b

variable {x : Row} {j : Int} {b : Bool} {y : Tape} {c : Cmd} {u : List Cmd}

theorem Live.read (h : Live x j b y) : x (j+1)=b := h.data.value

theorem Live.send (h : Live x j b (c.load y)) :
    Travel (run x c.gate.script.length) (j-7) (c.gate.send b) (rail y c.radius) c.outward 0 := by
  have e := turn h.data (g:=c.gate) h.left
  exact ⟨e.1,e.2⟩

theorem Live.right (h : Live x j b (c.load y)) (i : Nat) (hi : i<c.outward) :
    run x (c.gate.script.length+(10*i+2)) (j-7+i+1)=c.gate.send b := by
  rw [run_add]
  exact h.send.sample i hi

theorem Live.bend (h : Live x j b (c.load y)) :
    Live (run x c.clock) (j+6*(c.radius:Int)) (c.act b) (rail y c.radius) := by
  have v := h.send.returning
  rw [←run_add,←Nat.add_assoc,
    show j-7+↑c.outward-8=j+6*(c.radius:Int) by unfold Cmd.outward;omega] at v
  exact ⟨v.1,v.2⟩

theorem Live.back (h : Live x j b (c.load y)) (i : Nat) (hi : i≤c.radius) :
    run x (c.clock+10*i) (j+6*(c.radius:Int)-6*(i:Int)+1)=c.act b := by
  rw [run_add]
  exact FastReturn.sample h.bend.data h.bend.left i hi

theorem Live.next (h : Live x j b (c.load y)) :
    Live (run x c.ticks) j (c.act b) y := by
  have v := FastReturn.advance h.bend.data h.bend.left
  rw [←run_add,Int.add_sub_cancel] at v
  exact ⟨v.1,v.2⟩

theorem Live.execute (h : Live x j b (program y u)) :
    Live (run x (duration u)) j (answer u b) y := by
  induction u generalizing x b with
  | nil => exact h
  | cons c u ih =>
    rw [duration,run_add,answer]
    exact ih h.next

theorem append (u v : List Cmd) (y : Tape) :
    program y (u++v)=program (program y v) u := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,program,ih,program]

theorem at_boundary (u v : List Cmd) (h : Live x j b (program y (u++v))) :
    Live (run x (duration u)) j (answer u b) (program y v) := by
  rw [append] at h
  exact h.execute

theorem progress (c : Cmd) (u : List Cmd) : 0<duration (c::u) := by
  unfold duration Cmd.ticks Cmd.clock
  omega

theorem gate_at (u v : List Cmd) (n : Nat) (a : Bool)
    (h : Live x j b (program y (u++⟨Gate.test a,n⟩::v))) :
    run x (duration u) (j-3)=a ∧
    run x (duration u+(177+70*n)) (j+1)=(!(a && answer u b)) := by
  have p := at_boundary u _ h
  refine ⟨trigger p.left,?_⟩
  rw [run_add,show 177+70*n=(Cmd.mk (Gate.test a) n).ticks by
    unfold Cmd.ticks Cmd.clock Cmd.outward
    change 177+70*n=7+10*(15+6*n)+20+10*n
    omega]
  exact p.next.read.trans (Gate.nand_ok _ _)

end Rule30.Reflect
