import Rule30.BobbinLogicTailMirrorCarryPorts

/-! One low digit controls the replacement of every gap in a finite
array of arbitrary-length registers. All the output phases, gap words
and register lengths are visible together on the ninth source sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ports
open HiddenTile.Ivy.Fifo (line)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 850000

inductive Layout
  | endAt (f : Bool → State)
  | more (g : Bool → Tape) (m : Nat) (rest : Layout)

def load : Layout → Tape
  | .endAt f => gap (fun b => (f b).ones)++stop (fun b => (f b).write)
  | .more g m a => gap g++store m++load a

def goal (b : Bool) : Layout → State
  | .endAt f => f b
  | .more g m a => pre (g b++zeros m) (goal b a)

theorem deliver (b : Bool) (a : Layout) :
    Sends (dock b) (load a) (Select.border b (goal b a).write) (goal b a).ones := by
  induction a with
  | endAt f =>
    have h := (emit b (fun v => (f v).ones)).join (endAt b (fun v => (f v).write))
    rw [List.append_nil] at h
    exact h
  | more g m a ih =>
    exact ((emit b g).join (preserve b m)).join ih

def initial (r : Bank) (a : Layout) := State.mk 0 (r.data++start++load a)
def result (r : Bank) (a : Layout) := pre (ones r.units) (goal r.low a)
def binary (r : Bank) (a : Layout) := Energy.literal 0 (initial r a).ones

theorem run (r : Bank) (a : Layout) : turns (initial r a) 9=result r a := by
  have y := (beginAt r).join (deliver r.low a)
  have c := Scale.closes (p:=0) (q:=(goal r.low a).write)
      (a:=r.data++start++load a) (i:=Select.path r.low)
      (by rw [y.1];cases r.low <;> rfl)
  rw [y.2,show (Select.path r.low).length=9 by cases r.low <;> rfl] at c
  exact c

theorem observed (r : Bank) (a : Layout) :
    let w := binary r a
    read w (stamp w 9)=result r a := by
  dsimp only
  rw [Fifo.exact,binary,Energy.install]
  exact run _ _

theorem halt (r : Bank) (a : Layout) :
    (∃t,line source (binary r a) t=[]) ↔ drains (result r a) := by
  rw [Fifo.halt,binary,Energy.install,Depth.drop _ 9]
  change drains (turns (initial r a) 9) ↔ _
  rw [run]

/-- A direct re-entry into any two-gap state, including a new selector
command in each gap. Both increments and the new low digit are under
control of the stored bit. -/
def edit (n : Nat) (f : Bool → Select.Registers) (x y : Bool → Tape) :=
  Layout.more (fun b => ones (f b).west++marker (f b).bit++x b++zeros (f b).east)
    n (.endAt (fun b => ⟨0,y b⟩))

def state (s : Select.Registers) (x y : Tape) :=
  State.mk 0 (ones s.west++marker s.bit++x++zeros s.east++y)

theorem update (s : Select.Registers) (f : Bool → Select.Registers) (x y : Bool → Tape) :
    turns (initial ⟨s.west,s.bit⟩ (edit s.east f x y)) 9=
      state (Select.next s f) (x s.bit) (y s.bit) := by
  rw [run]
  simp only [result,edit,goal,state,pre,Select.next,ones_add,zeros,Action.rep.add,
    List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ports
