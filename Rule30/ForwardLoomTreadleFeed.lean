import Rule30.ForwardLoomTreadleTables

/-! Input bit n chooses one fixed block. Startup blocks can mask
the four observation instructions without changing the state. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine

abbrev Stream := Nat → Bool
def history (q : Four) (w : Stream) : Nat → Four
  | 0 => q
  | n+1 => (history q w n).push (w n)
def enable (m n : Nat) := decide (m≤n)
def script (m : Nat) (w : Stream) (n : Nat) := block (enable m n) (w n)
def feed (m : Nat) (w : Stream) : Feed := fun t => opcode (script m w (t/29))[t%29]!
def label (q : Four) (w : Stream) (m k : Nat) := state (feed m w) 0 (station q) k
def Ready (x : Row) (q : Four) (w : Stream) (m : Nat) :=
  Aligned x (feed m w) 0 (station q)
def board (q : Four) (w : Stream) (m : Nat) := place (supply (feed m w) 0) (station q)

theorem starts (q : Four) (w : Stream) (m : Nat) : Ready (board q w m) q w m :=
  initial _ _ _

theorem lookup (m : Nat) (w : Stream) (n j : Nat) (h : j<29) :
    feed m w (29*n+j)=opcode (script m w n)[j]! := by
  rw [feed,show (29*n+j)/29=n by omega,show (29*n+j)%29=j by omega]

theorem whole (m : Nat) (w : Stream) (q : Four) (n : Nat) :
    state (feed m w) (29*n) (station q) 29=station (q.push (w n)) := by
  have e := Program.process (feed m w) (script m w n) (29*n) (station q) (by
    intro j h
    rw [script,size] at h
    exact lookup m w n j h)
  rwa [script,size,next] at e

theorem arrive (q : Four) (w : Stream) (m n : Nat) :
    label q w m (29*n)=station (history q w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold label at *
    rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,whole,history]

theorem inside (q : Four) (w : Stream) (m n j : Nat) (l : j≤29) :
    label q w m (29*n+j)=exec ((script m w n).take j) (station (history q w n)) := by
  have h : j≤(script m w n).length := by rw [script,size];omega
  have e := Program.process (feed m w) ((script m w n).take j) (29*n)
    (station (history q w n)) (by
      intro i g
      rw [List.length_take,Nat.min_eq_left h] at g
      rw [lookup _ _ _ _ (by omega)]
      simp [g])
  rw [List.length_take,Nat.min_eq_left h] at e
  rw [label,Program.combine,Nat.zero_add,show state _ _ _ (29*n)=_ from arrive q w m n]
  exact e

end Rule30.ForwardLoom.Treadle
