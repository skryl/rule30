import Rule30.DrumMirrorInfinite
import Rule30.TwoFeedbackFive

/-! Eight 39-tick blocks. First six follow Tern. Last two return to
phase zero, copying or complementing the slot bit. -/
namespace Rule30.DrumPitch
open Packet Plan.Packed
open Two.Feedback
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def cmd (g : Fin 8) : List Nat :=
  match g.val with
  | 0 => [503273,375229,328065]
  | 1 => [389819,484867,447952]
  | 2 => [312126,98978,182520]
  | 3 => [459320,409004,110447]
  | 4 => [391525,323819,289602]
  | 5 => [382372,379288,518982]
  | 6 => [391056,370499,124142]
  | _ => [95822,43347,164335]

def source (g : Fin 8) (b : Bool) : Nat :=
  match g.val with
  | 0 => if b then 1258 else 1250
  | 1 => if b then 1249 else 801
  | 2 => if b then 801 else 3809
  | 3 => if b then 3815 else 2855
  | 4 => if b then 2852 else 420
  | 5 => if b then 422 else 1254
  | 6 => if b then 2852 else 420
  | _ => if b then 2852 else 420

def dest (g : Fin 8) (b : Bool) : Nat :=
  match g.val with
  | 0 => if b then 1249 else 801
  | 1 => if b then 801 else 3809
  | 2 => if b then 3815 else 2855
  | 3 => if b then 2852 else 420
  | 4 => if b then 422 else 1254
  | 5 => if b then 1249 else 801
  | 6 => if b then 1258 else 1250
  | _ => if b then 1250 else 1258

def phase (g : Fin 8) (b : Bool) : Fin 5 :=
  match g.val with
  | 0 => if b then 0 else 0
  | 1 => if b then 0 else 3
  | 2 => if b then 3 else 1
  | 3 => if b then 1 else 4
  | 4 => if b then 4 else 2
  | 5 => if b then 2 else 0
  | 6 => if b then 4 else 2
  | _ => if b then 4 else 2

def pin (g : Fin 8) (b : Bool) := (g.val==0 && b)
def lamp (g : Fin 8) (b : Bool) := (if g.val==7 then !b else !pin g b && phase g b==4)
def goal (g : Fin 8) (b : Bool) : Fin 5 :=
  if g.val<6 then Five.act (pin g b) (phase g b) else 0

def bounds (g : Fin 8) (b : Bool) : DrumMirror.Rail.Bounds :=
  match g.val with
  | 0 => if b then [(12,"33331"), (11,"33331"), (12,"33133")] else [(12,"33133"), (12,"31333"), (16,"33133")]
  | 1 => if b then [(11,"33313"), (11,"33331"), (14,"33331")] else [(12,"33331"), (11,"33331"), (13,"31333")]
  | 2 => if b then [(12,"33331"), (16,"33313"), (17,"33331")] else [(14,"31333"), (16,"13333"), (15,"33331")]
  | 3 => if b then [(13,"33331"), (14,"33133"), (16,"13333")] else [(11,"33331"), (12,"33133"), (12,"33331")]
  | 4 => if b then [(13,"33313"), (14,"33331"), (13,"33313")] else [(12,"33331"), (14,"13333"), (12,"33313")]
  | 5 => if b then [(12,"33331"), (14,"33331"), (15,"33133")] else [(14,"33331"), (13,"33331"), (13,"33331")]
  | 6 => if b then [(13,"33313"), (12,"33133"), (12,"33133")] else [(12,"33331"), (15,"33331"), (16,"31333")]
  | _ => if b then [(15,"33313"), (16,"33331"), (16,"1313311")] else [(12,"1133311"), (14,"33331"), (15,"33331")]

def launch (g : Fin 8) (b : Bool) := evolve (join 1 19 (cmd g).head! (source g b)) 8

theorem length : ∀ g, (cmd g).length=3 := by decide +kernel

theorem safeCommands : ∀ g, (cmd g).all safe=true := by decide +kernel

theorem outputs : ∀ g b, DrumMirror.Rail.check 12 (dest g b) (cmd g) (bounds g b)
    12 (source g b)=true := by decide +kernel

theorem table : ∀ g b, (source g b).testBit 3=pin g b ∧
    (launch g b).testBit 14=lamp g b ∧
    (∀ i : Fin 8,(source g b).testBit (4+i.val)=(Five.packet (phase g b)).testBit i.val) ∧
    (∀ i : Fin 8,(dest g b).testBit (4+i.val)=
      (Five.packet (goal g b)).testBit i.val) := by decide +kernel

theorem unique : ∀ s v : Fin 5,
    (∀ i : Fin 8,(Five.packet s).testBit i.val=(Five.packet v).testBit i.val) → s=v :=
  by decide +kernel

end Rule30.DrumPitch
