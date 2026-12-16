import Rule30.PentaPitchSource
import Rule30.PulseCycle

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

open Rotor.Front.Pulse (eventuallyRepeats half_period)

theorem repeatStock (p : Program Q) (c : Code Q) (d : Token Q) (j : Nat) :
    (stream p c d).tape (j+c.size)=(stream p c d).tape j := by
  let v := stream p c d
  have step (i : Nat) : v.op (i+c.size)=v.op i := by
    simp only [v,stream,control,phaseLetter]
  have h (n i : Nat) : v.build (i+c.size) n=v.build i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Device.Stream.build,Device.Stream.build,step,
          show i+c.size+1=i+1+c.size by omega,ih]
  funext a
  exact congrFun (h _ j) a

theorem periodic (p : Program Q) (c : Code Q) (d : Token Q) :
    eventuallyRepeats (seed p c d) := by
  let v := stream p c d
  let n := v.clock c.size
  have hn : 0<n := by
    have := v.grows (Nat.zero_le c.size)
    have := c.large
    unfold n
    omega
  apply half_period (13*n) 0 (19*n) (-(19*(n:Int))) (by omega)
  intro j l
  have a := (v.execute (phase false) c.size).base (j+↑(19*n:Nat)) (by omega)
  have b := (v.start (phase false)).base (j+↑(19*n:Nat)) (by omega)

  have h : v.tape c.size=v.tape 0 := by simpa using repeatStock p c d 0
  rw [h,←b] at a
  change run (v.input _) (13*n) (j+↑(19*n:Nat)-6*(n:Int))=_ at a
  rw [show j+↑(19*n:Nat)-6*(n:Int)=j+↑(13*n:Nat) by omega] at a
  rw [Ruler.frame,Ruler.frame,Int.natCast_zero,Int.add_zero]
  exact a


end Rule30.Penta.Pitch
