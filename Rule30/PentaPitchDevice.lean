import Rule30.PentaPitchMask
import Rule30.TwoFiveDeviceStream

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

open Control

def queries : Bits → Device
  | [] => Device.skip
  | b::w => (Device.ask b).seq (queries w)

theorem queriesCost (u : Bits) : (queries u).cost=3*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [queries,Device.cost_seq,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem queriesLoad (u : Bits) (y : Row) :
    Dense.load (queries u).tape y=Five.load u y := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [queries,Device.seq,Device.tape_append,ih]
    rfl

def device (R : Nat) (t : Bool) :=
  (queries (front R false)).seq ((close t).seq (queries (rest R)))

theorem deviceCost (l : 2≤R) (t : Bool) :
    (device R t).cost=3*width R := by
  rw [device,Device.cost_seq,Device.cost_seq,cost,queriesCost,queriesCost,
      frontLength l,rest,zerosLength,width]
  omega

theorem deviceLoad (R : Nat) (t : Bool) (y : Row) :
    Dense.load (device R t).tape y=western R t false y := by
  simp only [device,Device.seq,Device.tape_append,queriesLoad]
  rfl


end Rule30.Penta.Pitch
