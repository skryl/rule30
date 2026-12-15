import Rule30.ForwardPulseGate

/-!
During a command there are at most two windows of eight timing
units. Read the parked ray at the bell. A 0 in the first window
gives a one head. A 0 in the second gives a zero head. Two 1s
give the empty alarm. Every nonempty result leaves the pair in
the same place, ready for the next command.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel install)
open Pulse (Word)
open CTS (Program)
open ForwardDelay (view beat along)

def opening (a U : Nat) := (17+16*a)*U

def closing (a U : Nat) := (43+16*a)*U

structure Reading where
  scene : Row
  value : Option Bool

def sense (U : Nat) (x : Row) : Reading :=
  let y := window (8*U) x
  if y.bit then
    let z := window (8*U) (frame y.scene (10*U))
    ⟨z.scene,if z.bit then none else some false⟩
  else ⟨frame y.scene (18*U),some true⟩

theorem vacant (p : Program) (j a : Nat) {n : Nat}
    (h : 2*n<(panel p).distance (j+1)) :
    sense (beat p j) (view (install p j []) (opening a (beat p j)) (rail (panel p).source n))=
      ⟨view (install p j []) (closing a (beat p j)) (anchor (panel p) (j+2)),none⟩ := by
  have g := bell p j [] (m:=17+16*a) (i:=1) (v:=4+4*a) (by simp [Queue.body];omega)
    (by decide) h
  have z := bell p j [] (m:=35+16*a) (i:=2) (v:=4+2*a) (by simp [Queue.body];omega)
    (by decide) (deeper (q:=panel p) (by omega : j+1<j+2))
  rw [sense,opening,g]
  simp only [show decide (1<3)=true by decide,if_true,along,anchor,←Nat.add_mul,
    show 17+16*a+8+10=35+16*a by omega,z,show decide (2<3)=true by decide,closing,
    show 35+16*a+8=43+16*a by omega]

theorem full (p : Program) (j a : Nat) (b : Bool) (w : Word) {n : Nat}
    (h : 2*n<(panel p).distance (j+1)) :
    sense (beat p j)
        (view (install p j (b::w)) (opening a (beat p j)) (rail (panel p).source n))=
      ⟨view (install p j (b::w)) (closing a (beat p j)) (anchor (panel p) (j+3)),some b⟩ := by
  have eq := Queue.twice w
  have u : (panel p).distance (j+1)<(panel p).distance (j+3) := by
    have x := (panel p).decreasing (by omega : j+1<j+3)
    have y := (panel p).geometry (j+1)
    have z := (panel p).geometry (j+3)
    omega
  cases b with
  | false =>
    have g := bell p j (false::w) (m:=17+16*a) (i:=1) (v:=5+4*a+2*Queue.body w)
      (by simp [Queue.body,Bool.toNat];omega) (by decide) h
    have z := bell p j (false::w) (m:=35+16*a) (i:=3) (v:=2+a+Queue.body w/2)
      (by simp [Queue.body,Bool.toNat];omega) (by decide)
      (deeper (q:=panel p) (by omega : j+1<j+3))
    rw [sense,opening,g]
    simp only [show decide (1<3)=true by decide,if_true,along,anchor,←Nat.add_mul,
      show 17+16*a+8+10=35+16*a by omega,z,show decide (3<3)=false by decide,closing,
      show 35+16*a+8=43+16*a by omega,Bool.false_eq_true,if_false]
  | true =>
    have g := bell p j (true::w) (m:=17+16*a) (i:=3) (v:=1+a+Queue.body w/2)
      (by simp [Queue.body,Bool.toNat];omega) (by decide) (Nat.lt_trans h u)
    rw [sense,opening,g]
    simp only [show decide (3<3)=false by decide,Bool.false_eq_true,if_false,along,
      ←Nat.add_mul,show 17+16*a+8+18=43+16*a by omega,closing]

theorem symbol (p : Program) (j a : Nat) (w : Word) {n : Nat}
    (h : 2*n<(panel p).distance (j+1)) :
    (sense (beat p j)
      (view (install p j w) (opening a (beat p j)) (rail (panel p).source n))).value=w.head? := by
  cases w with
  | nil => rw [vacant p j a h];rfl
  | cons b w => rw [full p j a b w h];rfl

end Rule30.ForwardPulse
