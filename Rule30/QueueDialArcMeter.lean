import Rule30.QueueDialArcRay

/-! Retain the previous command mark q and a factor f in {1,4}.
At the next command the new mark z produces a first positive
pulse. Count old pulses through that tick to identify the head.
The ratio is 2f on a low or empty command and 8f on a high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def factor (b : Bool) := if b then 1 else 4
def rate (b : Bool) := if b then 8 else 2

def set (x : Row) (n q f : Nat) :=
  (f=1 ∨ f=4) ∧ ∃i,train x q i ∧ 2^i*f=2^(3*n)

def sense (x : Row) (q f s z : Nat) (b a : Bool) (u : Nat) :=
  Glint.flash x s z=true ∧ (a=true ↔ record x s) ∧
    next x z s u ∧ wait x q (f*rate b) s u

theorem start (w : Word) : set (seed w) 0 0 1 :=
  ⟨.inl rfl,0,edge w,rfl⟩

theorem limited {x : Row} {n q f : Nat} (h : set x n q f) (b : Bool) :
    f*rate b ∈ [2,8,32] := by
  rcases h.1 with rfl|rfl <;> cases b <;> decide

theorem renew (w : Word) (n : Nat) (b : Bool) :
    set (seed w) (n+1) (depth w (Glint.atHead n b)) (factor b) := by
  refine ⟨by cases b <;> decide,_,marked w _,?_⟩
  cases b <;> simp [factor,Glint.atHead,Nat.mul_succ,Nat.pow_add] <;> omega

theorem power (n : Nat) (b : Bool) : 2^(Glint.atHead n b)=2^(3*n)*rate b := by
  cases b <;> simp [Glint.atHead,rate,Nat.pow_add]

theorem rates {n : Nat} {b c : Bool} (h : 2^(3*n)*rate b=2^(3*n)*rate c) : b=c := by
  have g := Nat.mul_left_cancel (Nat.two_pow_pos _) h
  cases b <;> cases c <;> first | rfl | contradiction

variable (w : Word) {n q f : Nat}

theorem reading (h : set (seed w) n q f) (s : Nat) (c : Bool) (k : Nat)
    (g : s=2^(Glint.atHead n c)*(2*k+1)) (z : Nat) (b a : Bool) (u : Nat) :
    sense (seed w) q f s z b a u ↔
      z=depth w (Glint.atHead n c) ∧ b=c ∧ (a=true ↔ k=0) ∧ u=s+2^(Glint.atHead n c) := by
  obtain ⟨_,i,y,e⟩ := h
  have d : 2^(Glint.atHead n c)∣s := ⟨_,g⟩
  have l : 2^i∣s := by
    apply Nat.dvd_trans _ d
    rw [power,←e,Nat.mul_assoc];exact Nat.dvd_mul_right _ _
  have j := counts y (f*rate b) s u l
  rw [←Nat.mul_assoc,e] at j
  rw [sense,Glint.detects w s _ k g,fresh w s _ k g,j]
  apply and_congr_right
  rintro rfl
  rw [period (marked w _) _ _ d]
  constructor
  · rintro ⟨a,p,v⟩
    have r := Nat.add_left_cancel (v.symm.trans p)
    rw [power] at r
    exact ⟨rates r,a,p⟩
  rintro ⟨rfl,y,p⟩
  exact ⟨y,p,by rw [p,power]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
