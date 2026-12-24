import Rule30.QueueDialBeaconResult

/-! Launch a westward comparison from each nonnegative even site at
tick zero. At each tick test the current site, then its western
neighbor. First find the leading one. After that, use the alternating
right and left reference supplied by a single one on blanks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

def bit (x : Row) (s m : Nat) :=
  run x (m/2) (2*↑s-↑(m/2:Nat)-↑(m%2:Nat))

def seen (x : Row) (s : Nat) : Nat → Bool
  | 0 => false
  | m+1 => seen x s m || bit x s m

def change (x : Row) (s m : Nat) :=
  seen x s m && (bit x s m != decide (m%2=0))

def found (x : Row) (s : Nat) : Nat → Bool
  | 0 => false
  | m+1 => found x s m || change x s m

def flash (x : Row) (s m : Nat) := change x s m && !found x s m

variable (w : Word)

def half := Beacon.delay w/2
def age (s : Nat) := body w-half w+s
def lead (s : Nat) := Beacon.delay w+2*s

theorem even : Beacon.delay w=2*half w := by
  cases w with
  | nil => rfl
  | cons b v =>
    unfold half;rw [Beacon.expansion];omega

theorem along (s m : Nat) :
    bit (line w) s m=
      frame Pin.single (body w-Beacon.delay w+m/2) (↑(lead w s)-↑m) := by
  rw [bit,Beacon.encoded,Beacon.seed,Beacon.field]
  congr 1;unfold lead;omega

theorem leading (s m : Nat) (g : m≤lead w s) :
    bit (line w) s m=decide (lead w s=m) := by
  rw [along,Pin.east _ _ (by omega),Pin.single]
  exact decide_eq_decide.mpr (by omega)

theorem passed (s m : Nat) :
    seen (line w) s m=true ↔ lead w s<m := by
  induction m with
  | zero => simp [seen]
  | succ m ih =>
    rw [seen,Bool.or_eq_true,ih]
    by_cases e : m≤lead w s
    · rw [leading w s m e,decide_eq_true_eq];omega
    exact iff_of_true (.inl (by omega)) (by omega)

theorem trail (s z : Nat) :
    bit (line w) s (lead w s+z)=
      frame (frame Pin.single (age w s)) (z/2) (-↑z) := by
  have a := even w
  have b := Beacon.fits w
  rw [along,←Ruler.add]
  congr 1
  · unfold age lead;omega
  omega

theorem expected (s z : Nat) :
    decide ((lead w s+z)%2=0)=frame Pin.single (z/2) (-↑z) := by
  have g := even w
  by_cases h : z%2=0
  · rw [decide_eq_true (by unfold lead;omega),show -(z:Int)= -2*↑(z/2:Nat) by omega,
      (Pin.west _).1]
  rw [decide_eq_false (by unfold lead;omega),(Pin.west _).2 _ (by omega)]

theorem changed (s z : Nat) (g : 0<z) :
    change (line w) s (lead w s+z)=true ↔
      frame (frame Pin.single (age w s)) (z/2) (-↑z)≠frame Pin.single (z/2) (-↑z) := by
  rw [change,(passed w s _).mpr (by omega),Bool.true_and,trail,expected]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
