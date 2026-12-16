import Rule30.DrumMirrorInfinite
import Rule30.TwoFeedbackFive

/-! Seven fixed 39-tick blocks. Each accepts two actual Tern phases.
Low register bit zero is three sites west of the Tern packet origin. -/
namespace Rule30.DrumLatch
open Packet Plan.Packed
open Two.Feedback
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cmd (g : Fin 7) : List Nat :=
  match g.val with
  | 0 => [176065,450835,278988]
  | 1 => [114558,131790,308854]
  | 2 => [356481,385688,328424]
  | 3 => [491797,357071,110019]
  | 4 => [351317,133062,107915]
  | 5 => [495225,427838,429771]
  | _ => [509369,162084,191758]

def source (g : Fin 7) (b : Bool) : Nat :=
  match g.val with
  | 0 => if b then 1426 else 626
  | 1 => if b then 209 else 401
  | 2 => if b then 624 else 1904
  | 3 => if b then 403 else 1427
  | 4 => if b then 1907 else 211
  | 5 => if b then 403 else 1427
  | _ => if b then 1908 else 208

def dest (g : Fin 7) (b : Bool) : Nat :=
  match g.val with
  | 0 => if b then 209 else 401
  | 1 => if b then 624 else 1904
  | 2 => if b then 403 else 1427
  | 3 => if b then 1907 else 211
  | 4 => if b then 1426 else 626
  | 5 => if b then 1908 else 208
  | _ => if b then 1904 else 624

def phase (g : Fin 7) (b : Bool) : Fin 5 :=
  match g.val with
  | 0 => if b then 4 else 0
  | 1 => if b then 2 else 3
  | 2 => if b then 0 else 1
  | 3 => if b then 3 else 4
  | 4 => if b then 1 else 2
  | 5 => if b then 3 else 4
  | _ => if b then 1 else 2

def pin (g : Fin 7) (b : Bool) := (g.val==6 && b)
def lamp (g : Fin 7) (b : Bool) := (!pin g b && phase g b==4)

def bounds (g : Fin 7) (b : Bool) : DrumMirror.Rail.Bounds :=
  match g.val with
  | 0 => if b then [(13,"33313"), (12,"33331"), (13,"33313")] else [(12,"33133"), (12,"33331"), (14,"33331")]
  | 1 => if b then [(13,"33313"), (13,"33133"), (15,"33313")] else [(13,"13333"), (14,"33313"), (14,"33331")]
  | 2 => if b then [(13,"33313"), (13,"33331"), (16,"33313")] else [(10,"31333"), (12,"33313"), (12,"33331")]
  | 3 => if b then [(11,"33133"), (13,"33313"), (13,"33331")] else [(10,"33331"), (10,"31333"), (12,"33313")]
  | 4 => if b then [(12,"33133"), (14,"33133"), (11,"33331")] else [(13,"33313"), (14,"33313"), (16,"33313")]
  | 5 => if b then [(11,"33133"), (11,"33331"), (13,"33331")] else [(12,"33313"), (12,"33331"), (14,"33331")]
  | _ => if b then [(11,"33331"), (11,"33331"), (12,"33313")] else [(12,"33331"), (12,"33133"), (15,"13333")]

def launch (g : Fin 7) (b : Bool) := evolve (join 1 19 (cmd g).head! (source g b)) 8

theorem length : ∀ g, (cmd g).length=3 := by decide +kernel

theorem safeCommands : ∀ g, (cmd g).all safe=true := by decide +kernel

theorem outputs : ∀ g b, DrumMirror.Rail.check 11 (dest g b) (cmd g) (bounds g b)
    11 (source g b)=true := by decide +kernel

theorem table : ∀ g b, (source g b).testBit 2=pin g b ∧
    (launch g b).testBit 13=lamp g b ∧
    (∀ i : Fin 8,(source g b).testBit (3+i.val)=(Five.packet (phase g b)).testBit i.val) ∧
    (∀ i : Fin 8,(dest g b).testBit (3+i.val)=
      (Five.packet (Five.act (pin g b) (phase g b))).testBit i.val) := by decide +kernel

theorem unique : ∀ s v : Fin 5,
    (∀ i : Fin 8,(Five.packet s).testBit i.val=(Five.packet v).testBit i.val) → s=v :=
  by decide +kernel

end Rule30.DrumLatch
