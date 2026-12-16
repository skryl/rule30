import Rule30.DoubleRelayBobbinTrackSoloDriftStation

/-! An arbitrary finite independent timing word can be followed by padding to carry the actual generated signals over any prescribed finite prefix. Neither the padding nor its length changes the listener. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

def pack : Word → Nat
  | [] => 0
  | b::u => b.toNat+8*pack u

def pad (p : CTS.Program) (width bound : Nat) (u : Word) :=
  u ++ List.replicate (bound+(width+bound*largest p)+1) false ++ [true]

theorem digit (u : Word) (n : Nat) :
    pack u/2^(3*n)%8=((u[n]?).getD false).toNat := by
  induction n generalizing u with
  | zero =>
    cases u with
    | nil => rfl
    | cons b u => cases b <;> simp [pack] <;> omega
  | succ n ih =>
    cases u with
    | nil => simp [pack]
    | cons b u =>
      rw [Nat.mul_succ 3 n,Nat.pow_add,Nat.mul_comm _ (2^3),←Nat.div_div_eq_div_mul,pack,
        show (b.toNat+8*pack u)/2^3=pack u by cases b <;> simp <;> omega,ih]
      simp

theorem legal (u : Word) : Allowed (pack u) := by
  intro n
  rw [digit]
  cases u[n]?.getD false <;> decide

theorem tall (u : Word) : 2^(3*u.length)≤pack (u++[true]) := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons b u ih =>
    rw [List.length_cons,List.cons_append,pack,Nat.mul_succ 3,Nat.pow_add,Nat.mul_comm _ (2^3)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_left ..)

theorem room (p : CTS.Program) (m h : Nat) (u : Word) :
    far p m h≤wait p (pack (pad p m h u)) := by
  let a := 3*h+3*(m+h*largest p)
  let s := u++List.replicate (h+(m+h*largest p)+1) false
  have t : a+3≤3*s.length := by simp only [s,a,List.length_append,List.length_replicate];omega
  have y := Nat.le_trans (Nat.pow_le_pow_right (show 0<2 by decide) t) (tall s)
  rw [Nat.pow_add] at y
  have b := Nat.pow_le_pow_right (show 0<2 by decide) (show 3*h≤a by unfold a;omega)
  have z := Nat.two_pow_pos a
  rw [far,delay,wait,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  change 2^a+1+2^(3*h)*3≤pack (s++[true])
  omega

variable {p : CTS.Program} {f : End.Code} {w : Word} {n h m : Nat}

theorem contact (u : Word) (l : w.length≤m) (v : n≤h) :
    let d := pack (pad p m h u)
    emission p w n .head<wait p d+data p n := by
  intro d
  rw [spread]
  exact in_time p (offset p d) w n .head l v (Nat.le_trans (room p m h u) (Nat.le_add_right ..))

/-- Arrival of an independent side word in lockstep with the real
heads. Neither input to the theorem is used by the algorithm. -/
theorem timing (u : Word) (a : f.accept w) (live : ∀n,Retry.tape p w n≠[]) (n : Nat) :
    let C := seen p (pack u) w
    (memory p f C (n+1)).r / 2^(3*n) = ((u[n]?).getD false).toNat ∧
    some (read p f C n)=(Retry.tape p w n).head? := by
  intro C
  refine ⟨?_,answer (legal u) a live n⟩
  unfold C
  rw [(loaded (legal u) a live (n+1)).exact,Nat.mul_succ 3 n,Nat.pow_add,
    Nat.mod_mul_right_div_self]
  exact digit u n

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo
