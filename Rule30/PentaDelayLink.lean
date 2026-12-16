import Rule30.PentaDelayBoard
import Rule30.PentaDrumLine

/-! Autonomous late-to-early transport at the actual Drum coordinates. This realizes one selected long wire in an isolated register. No later input is supplied to either branch. -/
namespace Rule30.Penta.Delay
open Rule30.Two.Feedback
open Five (Live Held packet load act eval compose)
open Five.Dwell (profile)
open Print (stepBy pulse)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {x y : Row} {s : Digit} {b : Bool} {u v : Word}

def altered (x : Row) (a : Nat) (c : Bool) : Row :=
  fun i => if i= -1-18*↑a then c else run x (39*a+8) i

theorem edited (x : Row) (a k : Nat) (c : Bool) (i : Int) :
    stepBy (resume (stepBy x a) c) (5+k) i =
      run (altered x a c) (39*(6+k)-8) (i-18*↑(a+(6+k):Nat)) := by
  have g : Cord.set (run (stepBy x a) 8) c =
      fun j => altered x a c (j-18*↑a) := by
    funext j
    rw [Cord.set,altered]
    rw [show stepBy x a=(fun i => run x (39*a) (i-18*↑a)) from funext (routed x a),
      Recurrent.translate,←run_add]
    split <;> split <;> first | rfl | omega
  rw [routed]
  unfold resume
  rw [g,Recurrent.translate,←run_add,Recurrent.translate]
  congr 1 <;> omega

def accepted (x : Row) (n t : Nat) (c : Bool) :=
  run x t (-1-18*↑n)=c ∧ Packet.Has (run x t) (-18*↑n) 8 (packet 2)

theorem atPhase {n : Nat} (g : AtPort (stepBy x n) b) : accepted x n (39*n) b := by
  have a := g.1
  rw [routed] at a
  refine ⟨a,?_⟩
  intro i l
  rw [g.2 i l,routed]
  congr 1 <;> omega

def Wire (x : Row) (a n : Nat) (b : Bool) :=
  run x (39*a+7) (-18*↑a)=(!b) ∧
  run x (39*a+8) (-1-18*↑a)=b ∧
  accepted x n (39*n) b ∧
  ∀c,accepted (altered x a c) n (39*(n-a)-8) c

theorem direct (a k : Nat) (h : Live (stepBy x a) (span k) endRow (phase b)) :
    Wire x a (a+(6+k)) b := by
  have p := compare k (x:=stepBy x a) (v:=[]) (y:=endRow) (b:=b) (by simpa using h)
  rw [show stepBy x a=(fun i => run x (39*a) (i-18*↑a)) from funext (routed x a),
      Recurrent.translate,←run_add,show 0-18*(a:Int)= -18*↑a by omega] at p
  have q : pulse x a=b := output (v:=bridge k) h
  rw [Print.physical] at q
  have d := wait k h
  rw [←Print.split] at d
  refine ⟨p,q,atPhase d,?_⟩
  intro c
  have e := assigned k h c
  have f := e.1
  rw [edited] at f
  rw [accepted,Nat.add_sub_cancel_left]
  refine ⟨f,?_⟩
  intro i l
  rw [e.2 i l,edited]
  congr 1 <;> omega

def install (a n : Nat) := board (script (a-5) (n-a-6))

theorem transfer (a n : Nat) (m : 5≤a) (l : a+6≤n) (east : Row) (b : Bool) :
    Wire (install a n east b) a n b := by
  have g := prepared (a-5) (n-a-6) east b
  rw [show 5+(a-5)=a by omega] at g
  have p := direct a (n-a-6) g
  rwa [show a+(6+(n-a-6))=n by omega] at p

theorem affine (P A : Tape) (j i r s : Nat) (east : Row) (b : Bool)
    (m : 5≤(254+41*P.length)*j+r)
    (l : (254+41*P.length)*j+r+6≤(254+41*P.length)*Drum.arrival P A j i+s) :
    let a := (254+41*P.length)*j+r
    let n := (254+41*P.length)*Drum.arrival P A j i+s
    Wire (install a n east b) a n b := transfer _ _ m l east b

theorem exampleWire (east : Row) (b : Bool) : Wire (install 418 1835 east b) 418 1835 b :=
  transfer _ _ (by decide) (by decide) east b

end Rule30.Penta.Delay
