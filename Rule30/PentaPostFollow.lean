import Rule30.PentaPostLead

/-! Follow the original Queue reader using only the stationary signal.
Every decision required to choose a polarity precedes the new sample. -/
namespace Rule30.Penta.Post
set_option Elab.async false
open Observer (Hands)
open TrackOrigin (board)
open Rotor.Front.Pair.Compass.Queue (skip)
open DoubleRelay.Bobbin.Track

variable (c p : CTS.Program) (w : List Bool)

def head (s : Hands) (n : Nat) :=
  (board c w).P*s.elapsed+1 + (board c w).P*skip (3*n) false

def probe (s : Hands) (n : Nat) :=
  (board c w).P*s.elapsed+1 + (board c w).P*Retry.alarmDelay (board c w) (3*n) 0

def high (q : Signal) (s : Hands) (n : Nat) :=
  read q (distance c w (3*n+1)) (head c w s n)

def vacancy (q : Signal) (s : Hands) (n : Nat) :=
  read q (distance c w (3*n+2)) (probe c w s n)

def follow (q : Signal) : Nat → Hands
  | 0 => ⟨Rotor.Front.Pair.Compass.Queue.launch 0 w,Rotor.Front.Pair.Compass.Queue.limit 0 w⟩
  | n+1 =>
    let s := follow q n
    Observer.advance p n s (high c w q s n) (vacancy c w q s n)

def sign (q : Signal) (n : Nat) :=
  polarity q (distance c w (3*n+1)) (head c w (follow c p w q n) n)

theorem synchronized (n : Nat) :
    follow c p w (trace (seed c w)) n = Observer.clock c p w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [follow,ih]
    simp only [high,vacancy,view]
    rfl

theorem transmitted (n : Nat) :
    (trace (seed c w) (distance c w (3*n+1)) ^^ sign c p w (trace (seed c w)) n) =
      Observer.bit c p w n := by
  rw [sign,synchronized,←read,view]
  rfl

variable {q q' : Signal} {d n : Nat}

theorem read_before (a : ∀i<d,q i=q' i) (e : n<d) (t : Nat) :
    read q n t = read q' n t := by
  rw [read,read,a n e,causal (d:=n) (fun i l => a i (by omega))]

theorem follow_before (a : ∀i<d,q i=q' i) (e : distance c w (3*n+1)≤d) :
    follow c p w q n = follow c p w q' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lo := earlier c w (r:=3*n+1) (s:=3*(n+1)+1) (by omega)
    have hi := earlier c w (r:=3*n+2) (s:=3*(n+1)+1) (by omega)
    rw [follow,follow,ih (by omega)]
    simp only [high,vacancy]
    rw [read_before a (Nat.lt_of_lt_of_le lo e),read_before a (Nat.lt_of_lt_of_le hi e)]

theorem sign_before (a : ∀i<d,q i=q' i) (e : distance c w (3*n+1)≤d) :
    sign c p w q n=sign c p w q' n := by
  rw [sign,sign,follow_before c p w a e,causal (d:=distance c w (3*n+1))
    (fun i l => a i (by omega))]

end Rule30.Penta.Post
