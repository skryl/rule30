import Rule30.TrackChimeRayResult

/-! The only unbounded external storage is two delay lengths.
An active delay counts down, moving one unit at a time to
an initially empty bin. Each transfer deposits one or eight units.
An ordinary tick advances the cursor and Rule 30 during the transfer. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 300000

structure Scene where
  row : Row
  rider : Ray.Cursor

def bit (z : Scene) := z.row z.rider.site
def tick (z : Scene) : Scene := ⟨Rule30.step z.row,Ray.step z.rider (bit z)⟩
def arm (z : Scene) : Scene := ⟨z.row,Ray.arm z.rider⟩

def wait (z : Scene) : Nat → Scene
  | 0 => z
  | n+1 => tick (wait z n)

theorem plus (z : Scene) (a b : Nat) : wait (wait z a) b=wait z (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [wait,ih,←Nat.add_assoc,wait]

theorem first (z : Scene) (n : Nat) : wait (tick z) n=wait z (n+1) := by
  rw [Nat.add_comm]
  exact plus z 1 n

theorem exact (x : Row) (t : Nat) (y : Ray.Cursor) (n : Nat) :
    wait ⟨run x t,y⟩ n=⟨run x (t+n),Ray.sweep x t y n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wait,ih,←Nat.add_assoc,run,Ray.sweep];rfl

/-- One unary delay transfer, with fixed gain selected before starting. -/
def transfer (gain : Bool) : Nat → Nat → Scene → Nat × Scene
  | 0,m,z => (m,z)
  | n+1,m,z => transfer gain n (m+if gain then 8 else 1) (tick z)

theorem timed (gain : Bool) (n m : Nat) (z : Scene) :
    transfer gain n m z=(m+(if gain then 8 else 1)*n,wait z n) := by
  induction n generalizing m z with
  | zero => simp [transfer,wait]
  | succ n ih =>
    rw [transfer,ih,first,Nat.mul_succ,Nat.add_assoc,Nat.add_comm _ (_*n)]

/-- Run a fixed number of complete transfers without gain. -/
def repeatDelay : Nat → Nat → Scene → Nat × Scene
  | 0,q,z => (q,z)
  | n+1,q,z =>
    let v := transfer false q 0 z
    repeatDelay n v.1 v.2

/-- Run n ordinary transfers, then one transfer with gain. -/
def stretch (n q : Nat) (z : Scene) :=
  let v := repeatDelay n q z
  transfer true v.1 0 v.2

theorem total (n q : Nat) (z : Scene) : repeatDelay n q z=(q,wait z (n*q)) := by
  induction n generalizing z with
  | zero => simp [repeatDelay,wait]
  | succ n ih =>
    simp only [repeatDelay,timed,Bool.false_eq_true,if_false,Nat.one_mul,Nat.zero_add]
    rw [ih,plus,Nat.succ_mul,Nat.add_comm q]

theorem expanded (n q : Nat) (z : Scene) :
    stretch n q z=(8*q,wait z ((n+1)*q)) := by
  simp only [stretch,total,timed,if_true,Nat.zero_add,plus,Nat.succ_mul]

/-- One appendant bit at a time. No access to a write address. -/
def write : Word → Nat → Scene → Nat × Scene
  | [],u,z => (u,z)
  | b::v,u,z =>
    let y := stretch (if b then 2 else 1) u z
    write v y.1 y.2

def value (w : Word) := Rotor.Front.Pair.Compass.Queue.body w/2

theorem cons (b : Bool) (w : Word) :
    value (b::w)=(if b then 3 else 2)+8*value w := by
  have := Rotor.Front.Pair.Compass.Queue.twice w
  unfold value
  rw [Rotor.Front.Pair.Compass.Queue.body]
  cases b <;> simp [Bool.toNat] <;> omega

theorem written (w : Word) (u : Nat) (z : Scene) :
    write w u z=(8^w.length*u,wait z (value w*u)) := by
  induction w generalizing u z with
  | nil => simp [write,wait,value,Rotor.Front.Pair.Compass.Queue.body]
  | cons b w ih =>
    simp only [write,expanded]
    rw [ih,plus,cons,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul _ (8*value w),
      Nat.mul_assoc 8,Nat.mul_left_comm (value w) 8]
    cases b <;> rfl

end Rule30.TrackChime.Drum
