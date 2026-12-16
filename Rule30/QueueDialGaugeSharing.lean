import Rule30.QueueDialGaugeWords

/-! At any chosen generated block, both widths, both local waits, and the active rule depend only on the common prefix and the remaining length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
namespace Trial
open Penta (Tape)
open Penta.Binary (input children)
open ForwardLoom.Bobbin.Fifo (scan)
local notation "ph" => ForwardLoom.Bobbin.Fifo.phase

local notation "machine" => Penta.Binary.source
variable (P : Tape)

def command (u : Word) (m : Nat) := 10*(u.length+1+m)+3*u.length
def power (u : Word) (m : Nat) :=
  10*(u.length+1+m)+(data (machine P)).length+1+3*command u m
def count (u : Word) (m : Nat) :=
  3+3*m+(children P (scan (ph (10*(u.length+1+m))) (generated u)).ones).length
def headGauge (u : Word) (m : Nat) := 2^power P u m
def endGauge (u : Word) (m : Nat) := 2^(power P u m+3*count P u m)

theorem sizes (u v : Word) (b : Bool) :
    let w := raw (u++b::v)
    let n := command u v.length
    front (machine P) w n=headGauge P u v.length ∧ rear (machine P) w n=endGauge P u v.length := by
  intro w n
  have g : rank (machine P) w n=power P u v.length := by
    unfold rank w
    rw [Cursor.starts,Cursor.initial,length,List.length_append,List.length_cons,
      show u.length+(v.length+1)=u.length+1+v.length by omega]
    rfl
  have h : (flow (machine P) w n).length=count P u v.length := by
    change (flow _ _ (date u v)).length=_
    unfold w
    rw [cut,List.length_append,List.length_append,extent]
    rfl
  rw [front,rear,g,h]
  exact ⟨rfl,rfl⟩

theorem common (u v : Word) (b : Bool) :
    let w := raw (u++b::v)
    let n := command u v.length
    let h := headGauge P u v.length
    let r := endGauge P u v.length
    ∃t,path (machine P) (root (machine P) w) (scale (machine P) w) w n t h r ∧
      ∀c,order (frame (root (machine P) w) (t+h*4))
        (frame (root (machine P) w) (t+h*6)) c ↔ c=b := by
  intro w n h r
  have y : flow (machine P) w n=b::(!b)::false::(generated v++extra P u v) := cut P u v b
  have l : flow (machine P) w n≠[] := by rw [y];simp
  obtain ⟨a,d⟩ := sizes P u v b
  have s := route (machine P) w n (age (machine P) w n) h r
    (fun i e => prior _ _ n l i (by omega))
  refine ⟨_,s.mpr ⟨rfl,a.symm,d.symm⟩,?_⟩
  intro c
  have z := listen (machine P) w n b _ y c
  rw [first,a,six,←Ruler.add,←Ruler.add] at z
  exact z

theorem shared (u v : Word) (b : Bool) :
    let w := raw (u++b::v)
    let n := command u v.length
    let h := headGauge P u v.length
    let r := endGauge P u v.length
    ∃t,path (machine P) (root (machine P) w) (scale (machine P) w) w n t h r ∧
      ∀c,order (frame ((Bearing.code (machine P)).row w) (1+t+h*4))
        (frame ((Bearing.code (machine P)).row w) (1+t+h*6)) c ↔ c=b := by
  obtain ⟨t,g,f⟩ := common P u v b
  refine ⟨t,g,?_⟩
  intro c
  rw [Nat.add_assoc 1 t,Nat.add_assoc 1 t,←physical,←physical]
  exact f c

theorem unique (u v : Word) (e : flow (machine P) (raw u) (10*u.length)=
      flow (machine P) (raw v) (10*v.length)) : u=v := by
  rw [born,born] at e;exact injective _ _ e

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
