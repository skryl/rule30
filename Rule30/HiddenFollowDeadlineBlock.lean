import Rule30.HiddenFollowDeadlineRun

/-!
A reusable control block. An incoming deadline comparison first
becomes a live control cell d. A section applies any unary operation
q to d. The next delay counts one miss if q(d) is false, plus one
miss for each unsatisfied multiplexer slot. No limit on either delay
is assumed.
-/
namespace Rule30.HiddenFollow.Phase.Deadline
open Grid.Revisit.PhaseCounter.Mux (Slot pairs passed)
open Bridge (Arrival)
open Unary (Op)
open Tally (Placed Section)
open Ruler (frame)

structure Block where
  op : Op
  data : List Slot

namespace Block

def answer (b : Block) (d : Bool) := b.op.apply d && passed b.data
def count (b : Block) (d : Bool) := (!b.op.apply d).toNat+(b.data.length-dot (pairs b.data))
def cost (b : Block) := 7086+8650*b.data.length
def phase (b : Block) := 106+156*b.data.length
def width (b : Block) := 9426+11472*b.data.length
def port (b : Block) (j : Int) := j-↑b.width+↑b.cost
def commands (b : Block) := Bridge.commands true (pairs b.data)

def On (b : Block) (x : Row) (j : Int) :=
  Ready x j ∧ Placed x (j-738) 22 [.sample,.panel b.op] ∧
  Cold x (j-5721) 54 b.commands

theorem match_count (b : Block) (d : Bool) : decide (b.count d=0)=b.answer d := by
  obtain ⟨v,e⟩ := Grid.Revisit.PhaseCounter.Mux.total b.data
  rw [answer,count,←e]
  cases b.op.apply d <;> simp <;> omega

def out (q : Op) (d : Bool) :=
  (Section.panel q).dest (Section.sample.dest (dest d))

def ticks (q : Op) (d : Bool) := time d + Section.sample.cost (dest d) +
  (Section.panel q).cost (Section.sample.dest (dest d))

theorem head (q : Op) (d : Bool) :
    (Section.panel q).legal (Section.sample.dest (dest d))=true ∧
    finish (out q d) (Bridge.head true)=State.low ∧
    ticks q d+elapsed (out q d) (Bridge.head true)=7086+34*(!q.apply d).toNat := by
  cases q <;> cases d <;> decide +kernel

theorem effects (b : Block) (d : Bool) :
    distance b.commands=3705+11472*b.data.length ∧
    b.commands.length=4+12*b.data.length ∧
    finish (out b.op d) b.commands=State.low ∧
    ticks b.op d+elapsed (out b.op d) b.commands=b.cost+34*b.count d := by
  have ⟨w,l,_,_⟩ := Bridge.measure false true (pairs b.data)
  rw [Grid.Revisit.PhaseCounter.Mux.length] at w l
  refine ⟨by unfold commands;omega,by unfold commands;omega,?_⟩
  have ⟨_,r,f⟩ := head b.op d
  have ⟨_,_,y,g⟩ := total (pairs b.data)
  have k := (Grid.Revisit.PhaseCounter.Mux.total b.data).1
  rw [Grid.Revisit.PhaseCounter.Mux.length] at g
  rw [commands,Bridge.commands,finish_append,elapsed_append,r,y,cost,count]
  exact ⟨rfl,by omega⟩

variable {x : Row} {j : Int} {d : Bool} {b : Block}

theorem On.cell (h : b.On x j) (v : Input x j d) : run x 1040 (j-373)=d := by
  have g := (sample h.1 v h.2.1.1).raw
  rwa [frame,show j-1932+519+↑(1040:Nat)=j-373 by omega] at g

theorem On.produce (h : b.On x j) (v : Input x j d) :
    Arrival x (j-↑b.width) b.phase State.low (b.cost+34*b.count d) := by
  have ⟨g,k,c⟩ := h
  rw [Tally.Placed,Tally.Placed] at k
  have a := Section.pass k.1 (send g v) rfl
  have f : Arrival x (j-5721) 54 (out b.op d) (ticks b.op d) := by
    have e := Section.pass k.2.1 a (head b.op d).1
    rw [show j-738-↑Section.sample.size-↑(Section.panel b.op).size=j-5721 by
      change j-738-↑(1194:Nat)-↑(3789:Nat)=_;omega] at e
    exact e
  have q := f.go c
  obtain ⟨w,l,y,e⟩ := effects b d
  rw [w,l,y,e,show j-5721-↑(3705+11472*b.data.length:Nat)=j-↑b.width by
    unfold width;omega,show 54+13*(4+12*b.data.length)=b.phase by unfold phase;omega] at q
  exact q

theorem On.next (h : b.On x j) (v : Input x j d) :
    Input (run x b.cost) (b.port j) (b.answer d) := by
  have a := Grid.Revisit.PhaseCounter.Wheel.move (h.produce v) (k:=18) (by unfold phase cost;omega)
  rw [←match_count]
  exact natural a

end Block
end Rule30.HiddenFollow.Phase.Deadline
