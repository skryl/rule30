import Rule30.PentaPitchScan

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

def doublet (b : Wire.Bits) (k : Nat) := b k=true ∧ b (k+5)=true

theorem margin (g : Wired p c d s₀ w f) {j h : Nat} (a : found p c d f j h=true) :
    h+5<width c.size := by
  have := c.large
  rw [meaning g] at a
  rw [width]
  rcases a with b|b
  · have := ends g b
    omega
  omega

theorem marked (g : Wired p c d s₀ w f) (l : 10≤c.size) (e : sampled c f X) (k : Nat) :
    doublet (Wire.voltage (scanner p c d) X) k ↔
      ∃j,k=issued c.size j 4 ∧ flag p c d f j=true := by
  constructor
  · obtain ⟨j,h,rfl,b⟩ := division c k
    rw [doublet,scan e _ _ _ _ b]
    rintro ⟨a,v⟩
    rw [show issued c.size j h+5=issued c.size j (h+5) by
          rw [issued,issued,Nat.add_assoc],scan e _ _ _ _ (margin g a)] at v
    obtain ⟨rfl,t⟩ := (pair g l j h).mp ⟨a,v⟩
    exact ⟨j,rfl,t⟩

  rintro ⟨j,rfl,t⟩
  rw [doublet,show issued c.size j 4+5=issued c.size j (4+5) by
        rw [issued,issued,Nat.add_assoc],
    scan e _ _ j 4 (by rw [width];omega),scan e _ _ j (4+5) (by rw [width];omega)]
  exact (pair g l j 4).mpr ⟨rfl,t⟩


end Rule30.Penta.Pitch
