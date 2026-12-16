import Rule30.DoubleRelayBobbinTrackRetryRailSeekEdit

/-! Encode a control word in the observed wall time of the next hold.
The requested date is always in the future. Its low digits recover the
command address and payload without a hold count or stored word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open Rotor.Front.Pair.Compass
open Rail (unit)
open Rail.Seek (Memory)
set_option Elab.async false

theorem aligned {t n : Nat} (h : Sparse.Single.address t=n) (a : Nat) :
    Sparse.Single.address (t+2^(3*(n+1))*a)=n := by
  induction n generalizing t with
  | zero =>
    rw [Sparse.Single.address] at h ⊢
    split at h
    · omega
    split <;> omega
  | succ n ih =>
    rw [Sparse.Single.address] at h ⊢
    split at h
    next u =>
      have x : Sparse.Single.address (t/8)=n := by omega
      rw [Nat.mul_succ 3 (n+1),Nat.pow_add,show (2:Nat)^3=8 by rfl,
        Nat.mul_comm _ 8,Nat.mul_assoc,if_pos (by omega)]
      rw [show (t+8*(2^(3*(n+1))*a))/8=t/8+2^(3*(n+1))*a by omega,ih x]
    omega

variable (p : CTS.Program)

def width (n : Nat) := 3*n+3*(n*Sparse.largest p)+6
def capacity (n : Nat) := 2^width p n
def extent (t : Nat) := capacity p (Sparse.Single.address t)
def recover (t : Nat) := t%extent p t
def reserve (t : Nat) := extent p t*(t/extent p t+1)
def book (t v : Nat) := v+extent p v*((t+2*extent p t)/extent p v+1)

theorem positive (t : Nat) : 0<extent p t := Nat.two_pow_pos _

theorem div (n : Nat) : 2^(3*(n+1))∣capacity p n :=
  Nat.pow_dvd_pow _ (by unfold width;omega)

theorem trimmed {t n : Nat} (h : Sparse.Single.address t=n) (a : Nat) :
    Sparse.Single.address (t%(2^(3*(n+1))*a))=n := by
  induction n generalizing t with
  | zero =>
    have d : 2∣2^(3*(0+1))*a := Nat.dvd_mul_right_of_dvd (by decide) _
    rw [Sparse.Single.address] at h ⊢
    rw [Nat.mod_mod_of_dvd _ d]
    split at h <;> simp_all
  | succ n ih =>
    have d : 2∣2^(3*(n+1+1))*a :=
      Nat.dvd_mul_right_of_dvd (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow 2 (show 1≤3*(n+1+1) by omega)) _
    rw [Sparse.Single.address] at h ⊢
    rw [Nat.mod_mod_of_dvd _ d]
    split at h
    next u =>
      rw [if_pos u,Nat.mul_succ 3 (n+1),Nat.pow_add,show (2:Nat)^3=8 by rfl,
        Nat.mul_comm _ 8,Nat.mul_assoc,Nat.mod_mul_right_div_self,ih (by omega)]
    omega

theorem restored (t : Nat) :
    Sparse.Single.address (recover p t)=Sparse.Single.address t := by
  obtain ⟨m,u⟩ := div p (Sparse.Single.address t)
  rw [recover,extent,u]
  exact trimmed rfl m

theorem extent_book (t v : Nat) :
    Sparse.Single.address (book p t v)=Sparse.Single.address v := by
  obtain ⟨m,u⟩ := div p (Sparse.Single.address v)
  change extent p v=2^(3*(Sparse.Single.address v+1))*m at u
  rw [book,u,Nat.mul_assoc]
  exact aligned rfl _

theorem read {v : Nat} (h : v<extent p v) (t : Nat) :
    recover p (book p t v)=v := by
  rw [recover,extent,extent_book,←show extent p v=capacity p (Sparse.Single.address v) from rfl,
    book,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem next (t v : Nat) : t+2*extent p t<book p t v := by
  let y := t+2*extent p t
  have h := Nat.div_add_mod y (extent p v)
  have a := Nat.mod_lt y (positive p v)
  change y<v+extent p v*(y/extent p v+1)
  rw [Nat.mul_succ]
  omega

theorem interval (t : Nat) : t<reserve p t ∧ reserve p t≤t+extent p t := by
  have h := Nat.div_add_mod t (extent p t)
  have a := Nat.mod_lt t (positive p t)
  rw [reserve,Nat.mul_succ]
  omega

/-- The only mutable value needed at a hold besides the observed time. -/
abbrev Pending := Option Bool

structure Trigger where
  date : Nat
  pending : Pending
  deriving DecidableEq, Repr

def start (u : Trigger) := (Queue.panel p).P*u.date
def load (u : Trigger) : Memory := ⟨recover p u.date,u.pending⟩
def move (u : Trigger) (v : Memory) : Trigger := ⟨book p u.date v.value,v.pending⟩

theorem represented (u : Trigger) (v : Memory) (h : v.value<extent p v.value) :
    load p (move p u v)=v := by
  simp only [move,load,read p h]

theorem rank (u : Trigger) :
    (load p u).rank≤3*Sparse.Single.address (recover p u.date)+2 := by
  unfold Memory.rank
  cases h : (load p u).channel <;> simp [index,load]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
