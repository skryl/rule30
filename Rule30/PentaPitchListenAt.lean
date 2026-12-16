import Rule30.PentaPitchDoublet

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}
variable {X : Wire.Film}

def report (D : Nat) (b : Wire.Bits) (t : Nat) :=
  b t=true ∧ b (t+105*D)=true

theorem localPair {D N : Nat} (l : 3≤D) (u : 1≤N) (a m : Wire.Bits)
    (x : Wire.Film) (t : Nat) :
    report D (Wire.Train.watch D N a m x) t ↔
      ∃k,t=9+21*D*k ∧ doublet (Wire.voltage m x) k := by
  rw [report,Wire.Train.stationary l u,Wire.Train.stationary l u]
  have add (k : Nat) : 9+21*D*k+105*D=9+21*D*(k+5) := by rw [Nat.mul_add];omega
  constructor
  · rintro ⟨⟨k,rfl,b⟩,⟨i,h,g⟩⟩
    rw [add] at h
    have e := Nat.eq_of_mul_eq_mul_left (show 0<21*D by omega) (Nat.add_left_cancel h)
    subst i
    exact ⟨k,rfl,b,g⟩
  rintro ⟨k,rfl,b,g⟩
  exact ⟨⟨k,rfl,b⟩,⟨k+5,add k,g⟩⟩

def input (c : Code Q) (s : Two.Config Q) (j : Nat) := (start c s)[j]?.join.isSome


def alarmAt (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (x : Wire.Film) :=
  report (width c.size) (Wire.Train.watch (width c.size) (start c s).length
    (input c s) (scanner p c d) x)

def arrival (c : Code Q) (j : Nat) := 9+21*width c.size*issued c.size j 4

theorem stationary (g : Wired p c d s₀ w f) (l : 10≤c.size) (e : sampled c f X) (t : Nat) :
    alarmAt p c d s₀ X t ↔ ∃j,t=arrival c j ∧ flag p c d f j=true := by
  rw [alarmAt,localPair (widthLarge c) (nonempty c s₀)]
  constructor
  · rintro ⟨k,rfl,b⟩
    obtain ⟨j,rfl,h⟩ := (marked g l e k).mp b
    exact ⟨j,rfl,h⟩
  rintro ⟨j,rfl,h⟩
  exact ⟨_,rfl,(marked g l e _).mpr ⟨j,rfl,h⟩⟩


end Rule30.Penta.Pitch
