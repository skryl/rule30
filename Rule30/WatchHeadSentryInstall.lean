import Rule30.WatchHeadSentryPin

/-! A stationary Sentry receiver below an arbitrary Queue tap. The receiver can inspect its own changing input while the full Queue orbit survives. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def input (p : Program) (w : Word) (k n u : Nat) :=
  u%2^n + 2^n*Station.suffix p w ((panel p).tap k)

def offset (p : Program) (k n : Nat) : Int := 29+↑n-(panel p).tap k

theorem cover (p : Program) (w : Word) (k n u : Nat) (i : Int) (h : (panel p).tap k≤i) :
    installed (input p w k n u) (offset p k n+i)=install p 0 w i := by
  obtain ⟨a,rfl⟩ : ∃ a : Nat,i=(panel p).tap k+↑a := ⟨(i-(panel p).tap k).toNat,by omega⟩
  rw [show offset p k n+((panel p).tap k+↑a)=29+↑(n+a:Nat) by unfold offset;omega,
    loaded,input,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n)),
    if_neg (by omega),Nat.add_sub_cancel_left,Station.unpack,Queue.encoded]

theorem usable {u n : Nat} (a : 4≤n) (h : valid u) (p : Program) (w : Word) (k : Nat) :
    valid (input p w k n u) := by
  have d : 16 ∣ 2^n := Nat.pow_dvd_pow 2 a
  rw [valid,input,Nat.add_mod,Nat.mod_mod_of_dvd _ d,Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_right_of_dvd d _),Nat.add_zero,Nat.mod_mod]
  exact h

def mount (p : Program) (w : Word) (k n u : Nat) : Mount p w where
  x := installed (input p w k n u)
  d := offset p k n
  b := -offset p k n
  k := k
  cover := cover p w k n u
  tail := by
    intro i
    rw [reference,show offset p k n+(-offset p k n-↑i)= -↑i by omega,
      installed,Watched.Control.left]

theorem reads (p : Program) (w : Word) (k n u : Nat) (h : 4≤n) (g : valid u) (q : Bool) :
    (alarm q).eventually (mount p w k n u).x ↔ Halts cycle stop (input p w k n u) :=
  exactCycle (usable h g ..) q

open Watched.Control (Code)

def encoding (p : Program) (k n u : Code Nat) :=
  Watched.Control.encoding (fun _ => [])
    (fun w => pack (input p w (k w) (n w) (u w)))

theorem row (p : Program) (k n u : Code Nat) (w : Word) :
    (encoding p k n u).row w=(mount p w (k w) (n w) (u w)).x := by
  rw [encoding,Watched.Control.encoded _ _ _ (by rfl)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
