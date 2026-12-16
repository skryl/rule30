import Rule30.QueueVetoCargoCost

/-! One time for an entire width. Only the dyadic clock
stride changes. The extra factors are odd, leaving every
assigned tap in place. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

def Good (u : Nat) := u%2=1 ∧ u%13≠0

theorem Good.mul {u v : Nat} (a : Good u) (b : Good v) : Good (u*v) := by
  constructor
  · rw [Nat.mul_mod,a.1,b.1]
  have test : ∀ j k : Fin 13, j.val≠0 → k.val≠0 → j.val*k.val%13≠0 := by decide +kernel
  rw [Nat.mul_mod]
  exact test ⟨u%13,by omega⟩ ⟨v%13,by omega⟩ a.2 b.2

def pool : Nat → Word → Nat
  | 0,p => bill p false*bill p true
  | n+1,p => pool n (p++[false])*pool n (p++[true])

theorem whole (n : Nat) (p : Word) : Good (pool n p) := by
  induction n generalizing p with
  | zero => exact Good.mul (regular ..) (regular ..)
  | succ n ih => exact (ih _).mul (ih _)

theorem portion (w p : Word) (b : Bool) :
    ∃ u, Good u ∧ pool w.length p=bill (p++w) b*u := by
  induction w generalizing p with
  | nil =>
    rw [List.append_nil,List.length_nil,pool]
    cases b with
    | false => exact ⟨_,regular ..,rfl⟩
    | true => exact ⟨_,regular ..,Nat.mul_comm ..⟩
  | cons a w ih =>
    obtain ⟨u,g,h⟩ := ih (p++[a])
    rw [List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,pool]
    cases a with
    | false =>
      rw [h,Nat.mul_assoc]
      exact ⟨_,g.mul (whole ..),rfl⟩
    | true =>
      rw [Nat.mul_comm,h,Nat.mul_assoc]
      exact ⟨_,g.mul (whole ..),rfl⟩

def scale (n : Nat) := pool n []
def date (n : Nat) := 32*scale n

variable (w : Word) (b : Bool)

def factor := scale w.length/bill w b
def stride := 32*factor w b

theorem factorization : Good (factor w b) ∧ bill w b*factor w b=scale w.length := by
  obtain ⟨u,g,h⟩ := portion w [] b
  rw [List.nil_append] at h
  have a : 0<bill w b := by have := (regular w b).1;omega
  rw [factor,scale,h,Nat.mul_div_cancel_left _ a]
  exact ⟨g,rfl⟩

theorem common : stride w b*bill w b=date w.length := by
  rw [stride,Nat.mul_assoc,Nat.mul_comm (factor w b),(factorization w b).2,date]

theorem positive : 0<stride w b := by
  have := (factorization w b).1.1
  unfold stride
  omega

theorem oddFactor : factor w b%2=1 := (factorization w b).1.1

theorem nonzero (j : Nat) : stride w b*2^j%13≠0 := by
  induction j with
  | zero =>
    have := (factorization w b).1.2
    rw [Nat.pow_zero,Nat.mul_one,stride]
    omega
  | succ j ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

end Rule30.QueueVeto.Cargo
