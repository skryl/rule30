import Rule30.QueueDialSeesawResult
import Rule30.QueueDialBatonShunt

/-! Command 153066 writes the first of two independent bits on the standard late contact. Flipping that cell exchanges just that component in the returned packet. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def driver := Dense.cmd 153066
def tail := [140453,140453]
def row (y : Row) := driver.load (Dense.load tail y)
def before (a b : Bool) : Digit := if a then (if b then 1 else 4) else (if b then 0 else 2)
def after (a b : Bool) : Digit := if a then (if b then 1 else 0) else (if b then 3 else 2)
def stream (a b : Bool) := join 1 19 153066 (Five.packet (before a b))
def modified (a b d : Bool) :=
  let u := evolve (stream a b) 8
  if d then u ^^^ (1 <<< 10) else u

theorem safe : driver.Safe := Dense.shielded (by decide +kernel)

theorem numbers (a b : Bool) :
    (evolve (stream a b) 8).testBit 10=a ∧
    (evolve (stream a b) 7).testBit 12=(!a) := by decide +revert +kernel

def plans (a b d : Bool) : Dense.Steps := [
  [(16,"1133"),(8,"113"),(6,"13333"),(9,"31333")],
  [(16,"1133"),(8,"113"),(8,"13333"),(10,"31333")],
  [(15,"1133"),(8,"131"),(10,"31333"),(8,"13333")],
  [(15,"1133"),(7,"131"),(8,"33313"),(10,"33313")],
  [(17,"3131"),(9,"113"),(8,"13333"),(10,"31333")],
  [(17,"3131"),(9,"113"),(6,"13333"),(9,"31333")],
  [(16,"1133"),(8,"131"),(8,"33313"),(10,"33313")],
  [(16,"1133"),(8,"113"),(10,"31333"),(8,"13333")]][4*a.toNat+2*b.toNat+d.toNat]!

def valid (a b d : Bool) : Dense.Steps → Bool
  | (m,p)::(n,q)::ps =>
    let l := Stride.parse p
    let r := Stride.parse q
    let f := stream a b
    let g := modified a b d
    (elapsed l == 8) && checkSteps (evolve f 8) m 27 f l &&
    (elapsed r == 5) && checkSteps (evolve g 5) n m g r &&
    Five.check (after (a ^^ d) b) tail ps n (evolve g 5)
  | _ => false

theorem checked (a b d : Bool) : valid a b d (plans a b d)=true := by decide +revert +kernel

def write (x : Row) (d : Bool) := Quint.change (run x 8) d (-1)
def resume (x : Row) (d : Bool) : Row := fun i => run (write x d) 5 (i-6)
def sent (x : Row) (d : Bool) := Recurrent.frame (resume x d) 2

theorem front (h : Held x (row y) (before a b)) (d : Bool) :
    Has x (-19) 27 (stream a b) ∧
    LeftEq (resume x d) (Dense.load tail y) := by
  obtain ⟨u,k⟩ := readied safe h.base
  have z : Has x (-19) 19 153066 := u
  refine ⟨z.append (m:=8) (b:=Five.packet (before a b)) h.data,?_⟩
  intro i l
  have p := k i l
  change run x 13 (i+13-19)=_ at p
  rw [show 13=8+5 from rfl,run_add,show i+13-19=i-6 by omega] at p
  rw [resume,←p]
  apply light_cone
  intro j _ e
  cases d
  · rfl
  exact if_neg (by omega : j ≠ -1)

theorem emitted (h : Held x (row y) (before a b)) :
    run x 8 (-1)=a ∧ run x 7 0=(!a) := by
  have z := (front h false).1
  exact ⟨(z.after (m:=11) 8 (by decide) 10 (by decide)).symm.trans (numbers a b).1,
    (z.after (m:=13) 7 (by decide) 12 (by decide)).symm.trans (numbers a b).2⟩

end Rule30.Penta.Dial.Harp
