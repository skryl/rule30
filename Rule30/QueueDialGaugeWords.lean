import Rule30.QueueDialGaugePath

/-! Equal-sized blocks on the actual Penta appendants produce independently chosen triples at the head of the generated queue. -/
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

def digits : Word → Tape
  | [] => []
  | b::v => (if b then [1,3] else [3,1])++digits v

def raw (u : Word) := input (digits u)
def triple (b : Bool) : Word := [b,!b,false]
def generated (u : Word) := u.flatMap triple

theorem length (u : Word) : (raw u).length=10*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [raw,input,Penta.Binary.encode] at *
    rw [digits,List.flatMap_append,List.length_append,ih,List.length_cons]
    have y : ((if b then [1,3] else [3,1]).flatMap Penta.Binary.block).length=10 := by cases b <;> rfl
    rw [y];omega

theorem extent (u : Word) : (generated u).length=3*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [generated,List.flatMap_cons,List.length_append,←generated,ih,triple]
    simp;omega

theorem injective (u v : Word) (g : generated u=generated v) : u=v := by
  induction u generalizing v with
  | nil =>
    have y := extent v
    rw [←g] at y
    change 0=3*v.length at y
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons b u ih =>
    cases v with
    | nil =>
      have y := extent (b::u)
      rw [g,List.length_cons] at y
      change 0=3*(u.length+1) at y;omega
    | cons c v =>
      change b::(!b)::false::generated u=c::(!c)::false::generated v at g
      simp only [List.cons.injEq] at g
      rw [g.1,ih v g.2.2.2]

variable (P : Tape)

theorem bits (u : Word) : children P (digits u)=generated u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [digits,children,List.flatMap_append]
    unfold children at ih;rw [ih]
    cases b <;> rfl

theorem born (u : Word) : flow (Penta.Binary.source P) (raw u) (10*u.length)=generated u := by
  have a := Penta.Binary.produced P (raw u) 0
  change flow (Penta.Binary.source P) (raw u) (0+(raw u).length)=
    children P (scan 0 (input (digits u))).ones at a
  rw [length,Nat.zero_add,Penta.Binary.start] at a
  exact a.trans (bits P u)

def consumed (u v : Word) := 10*(u.length+1+v.length)
def date (u v : Word) := consumed u v+3*u.length
def extra (u v : Word) := children P (scan (ph (consumed u v)) (generated u)).ones

theorem cut (u v : Word) (b : Bool) :
    flow (Penta.Binary.source P) (raw (u++b::v)) (date u v)=
      (triple b++generated v)++extra P u v := by
  have f := born P (u++b::v)
  rw [List.length_append,List.length_cons,show u.length+(v.length+1)=u.length+1+v.length by omega,
    generated,List.flatMap_append,List.flatMap_cons,←generated,←generated] at f
  have a := Penta.Binary.sweep f
  rw [extent] at a
  exact a

theorem decision (u v : Word) (b : Bool) :
    reports (Penta.Binary.source P) (raw (u++b::v)) (date u v) ↔ b=true := by
  rw [correct,cut]
  · simp [triple]
  rw [cut];simp [triple]

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
