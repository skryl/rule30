import Rule30.Quad.AmpTransfer

/-!
Arbitrarily long prefixes run over the same literal rays infinitely
often. For every such replay a change at any intermediate write
affects every later selection up through the designated endpoint.
The claim includes the receiver at that endpoint.
-/
namespace Rule30.Quad.Amp
open Ruler

variable {a b i m : Nat}

private theorem fits (e : a≤level i) : slot i≤cursor 0 a := by
  unfold slot cursor;omega

theorem sweep (q : Bool) (w : List Op) (e : i≤m) (h : a≤level i) :
    Station (frame (initial q w) (epoch m-epoch i+8*a))
      (cursor 0 a) (cue w q a) (instr w a) (instr w (a+1)) := by
  have r := ((start q w).run a).station
  rw [List.drop_drop] at r
  have l := fits h
  exact r.copy (fun _ k => replay (cap q w).fixed e _ _ (by omega))

/-- The replacement occurs two ticks after the stage being tested.
All subsequent ticks are ordinary Rule 30, with no further loading. -/
theorem redirect (q : Bool) (w : List Op) (u v : Bool) (e : i≤m) (h : a<b) (r : b≤level i) :
    let z := frame (initial q w) (epoch m-epoch i+(8*a+2))
    let y := toggle z (cursor 0 a) u v
    Station (frame y (8*b-(8*a+2))) (cursor 0 b) (cue w q b ^^ v)
      (instr w b) (instr w (b+1)) := by
  let p := frame (initial q w) (8*a+2)
  have c (lo : Int) : Changes p (toggle p (cursor 0 a) u v) (cursor 0 a) u v lo :=
    fun _ _ _ => rfl
  have f := (transmit (a:=a) c h).station
  rw [List.drop_drop] at f
  apply f.copy
  have l := fits r
  intro k hk
  apply Ruler.same (a:=slot i-18) _ _ _ (by omega)
  intro j hj
  unfold p toggle
  rw [replay (cap q w).fixed e _ _ hj]

/-- Replacing just E after the first write in the replay inverts
the selected address at the endpoint, with both endpoint data bits
and both of its receiver inputs still present. -/
theorem last (q : Bool) (w : List Op) (e : i≤m) (h : 0<i) :
    let z := frame (initial q w) (epoch m-epoch i+2)
    let y := toggle z 0 false true
    Station (frame y (epoch i-2)) (slot i) (!(signal w q i))
      (record w i) (receiver w i) := by
  have l := level_at_least i
  have a := redirect q w false true e (a:=0) (b:=level i) (by omega) (Nat.le_refl _)
  rw [Bool.xor_true] at a
  exact a

end Rule30.Quad.Amp
