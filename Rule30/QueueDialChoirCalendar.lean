import Rule30.QueueDialChoirProgram

/-! A width-only calendar. Matching operands generate the same tape at the fourth-turn marker, so its absolute command age is fixed without testing the input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


def template (n : Nat) : Word :=
  true::(List.replicate (20*n+8) false ++ (Lace.Mark.rest ++ List.replicate (20*n) false))
def epoch (n : Nat) := age (Lace.Mark.index n) (template n)
def bundle (u : Pairs) := pack (raw bob++Lace.Mark.input u) 143
def period (u : Pairs) := Seal.period bob (bundle u)
def pace (u : Pairs) := 143*period u
def unit (u : Pairs) := pace u*2^Weft.index u
def cycles (u : Pairs) := period u*epoch u.length
def delay (u : Pairs) := 143*cycles u
def station (u : Pairs) := Lead.station u (cycles u) 0
def place (u : Pairs) := Lead.pin (station u)
def anchor (u : Pairs) := Lead.anchor (station u)
def opening (u : Pairs) := delay u+Lead.cost u
def launch (u : Pairs) := opening u+28
def due (u : Pairs) := opening u+Lead.due (station u)
def layout (u : Pairs) := Lead.layout bob (bundle u) u (cycles u) 0
def encode := Seal.encode (fun w => layout (decode w))
def row (u : Pairs) := encode.row (flatten u)
def visit (u : Pairs) (t j : Nat) := t+pace u*age j (Weft.tape u j)
def runner (u : Pairs) := reader (layout u) (Lace.Mark.input u)
def address (u : Pairs) := (layout u).runner.tap (Weft.rank u)

variable (u : Pairs)

theorem payload (h : Lace.same u) :
    children (u.flatMap Lace.Mark.thirds)=List.replicate (20*u.length) false := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    rw [Lace.same,List.map_cons,List.map_cons,List.cons.injEq] at h
    change a=b ∧ Lace.same u at h
    obtain ⟨rfl,y⟩ := h
    rw [List.flatMap_cons,children,List.flatMap_append,←children,←children,ih y,
      List.length_cons,show 20*(u.length+1)=20*u.length+20 by omega]
    cases a <;> rfl

theorem fixed (h : sameBits u=true) :
    Weft.tape u (Weft.index u)=template u.length := by
  have g : Lace.same u := (Lace.Mark.agrees u).mp h
  rw [Weft.tape,Weft.index,Lace.Mark.arrived u g,Lace.Mark.margin,Lace.Mark.back,payload u g];rfl

theorem installed : row u=(layout u).board := by
  rw [row,encode,Seal.encoded,QueueVeto.Clash.original]

theorem inverse : row u=(layout u).rewind := by
  rw [installed];symm
  apply Seal.Layout.inverse
  change period u ∣ 143*(period u*epoch u.length)
  rw [Nat.mul_left_comm]
  exact Nat.dvd_mul_right _ _

theorem dimensions (v : Pairs) (h : u.length=v.length) :
    period u=period v ∧ delay u=delay v ∧ due u=due v := by
  have m : (bundle u).length=(bundle v).length :=
    widths (raw bob++Lace.Mark.input u) (v:=raw bob++Lace.Mark.input v)
      (by rw [List.length_append,List.length_append,Weft.length,Weft.length,h]) 143
  have p : period u=period v := by unfold period Seal.period Seal.order Seal.radius Seal.width;rw [m]
  have d : cycles u=cycles v := by unfold cycles;rw [h,p]
  exact ⟨p,by unfold delay;rw [d],by unfold due opening delay station Lead.station Lead.cost;rw [d,h]⟩

theorem instant (h : sameBits u=true) (t : Nat) : visit u t (Weft.index u)=delay u+t := by
  rw [visit,fixed u h,delay,cycles,Nat.add_comm,pace,Nat.mul_assoc];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
