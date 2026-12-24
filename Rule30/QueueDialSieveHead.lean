import Rule30.QueueDialSieveTrip

/-! Decide the command at the selected station itself. Phase two
means a one. Phase zero with a missing second prior pulse means
empty. The other phase-zero case means a zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def answer (f : Stream) (s q : Nat) :=
  if q%3=2 then some true else if recent f s q 1=none then none else some false

def site (n : Nat) : Word → Nat
  | [] => 3*n
  | b::_ => Ripple.station n b

theorem picked (n : Nat) (v : Word) (q : Nat) :
    find feed (release (3*n) v) q ↔ q=site n v := by
  rw [search]
  cases v with
  | nil =>
    have h : Ripple.accepts root (release (3*n) []) (3*n) :=
      (Ripple.criterion ..).mpr ⟨2,rfl,rfl⟩
    exact Ripple.picked _ _ h q
  | cons b v => exact Ripple.picked _ _ (Ripple.selected n b v) q

theorem blocks (q k : Nat) : Ridge.prior (2^q*(k+1)) q=k := by
  have p := Nat.two_pow_pos q
  rw [Ridge.prior,Nat.mul_succ,show 2^q*k+2^q-1=2^q-1+2^q*k by omega,
    Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (by omega),Nat.zero_add]

theorem decoded (n : Nat) (v : Word) :
    answer feed (release (3*n) v) (site n v)=v.head? := by
  have p := Ridge.entry n v
  cases v with
  | nil =>
    have g : Ridge.prior (release (3*n) []) (3*n)=1 := blocks _ 1
    rw [site,answer,if_neg (by omega),if_pos ((missing _ _ _ p).mpr (by omega))];rfl
  | cons b v =>
    cases b
    · have f : site n (false::v)=3*n := by simp [site,Ripple.station]
      have g : Ridge.prior (release (3*n) (false::v)) (3*n)=5+8*body v := by
        rw [show release (3*n) (false::v)=2^(3*n)*(5+8*body v+1) by
          rw [release,body,Bool.toNat_false];congr 1;omega,blocks]
      rw [answer,f,if_neg (by omega),
        if_neg (fun h => by have := (missing _ _ _ p).mp h;omega)];rfl
    have f : site n (true::v)=3*n+2 := by simp [site,Ripple.station]
    rw [answer,f,if_pos (by omega)];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
