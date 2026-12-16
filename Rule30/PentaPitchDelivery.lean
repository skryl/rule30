import Rule30.PentaPitchListenAt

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

def delivered (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (X : Wire.Film) (m : Nat) :=
  admitAt c (m/width c.size) &&
    Wire.Train.loadedValue (width c.size) (start c s).length (input c s) (scanner p c d) X m

theorem initialBit (g : Wired p c d s₀ w f) {j : Nat} (l : j<(start c s₀).length) :
    (admitAt c j && input c s₀ j)=(f j).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,g.initial j l,input]
  constructor
  · rintro ⟨_,e⟩
    cases u : (start c s₀)[j]? with
    | none => rw [u] at e;contradiction
    | some v =>
      cases v with
      | none => rw [u] at e;contradiction
      | some a => exact ⟨a,rfl⟩
  rintro ⟨a,h⟩
  exact ⟨seeded c s₀ h,by rw [h];rfl⟩

theorem other (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) (X : Wire.Film)
    (m : Nat) (e : ¬width c.size∣m) : delivered p c d s X m=false := by
  rw [delivered,Wire.Train.off (widthLarge c) (nonempty c s) _ _ _ m e,Bool.and_false]


theorem delivers (g : Wired p c d s₀ w f) (l : 10≤c.size) (e : sampled c f X) (j : Nat) :
    delivered p c d s₀ X (width c.size*j)=(f j).2 := by
  have m := widthLarge c
  rw [delivered,Nat.mul_div_cancel_left _ (by omega),
    Wire.Train.slot m (nonempty c s₀)]
  by_cases a : j<(start c s₀).length
  · rw [if_pos a];exact initialBit g a
  rw [if_neg a]
  obtain ⟨k,h,u,b⟩ := division c (j-(start c s₀).length)
  rw [u,scan e p d k h b]
  have v : j=(start c s₀).length+width c.size*k+h := by unfold issued at u;omega
  rw [v]
  exact filtered g l k h b


end Rule30.Penta.Pitch
