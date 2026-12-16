import Rule30.PentaPitchFilm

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

abbrev Line := Wire.Train.State
def arm (c : Code Q) (z : Line) (i : Int) :=
  z.first 31 i && (Wire.western (fun m => admitAt c (m/width c.size)) i && z.back (i+1))

def drive (c : Code Q) (x : Row) (z : Line) : Row := fun i => x i || arm c z i

def line (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (X : Wire.Film) :=
  Wire.Train.loaded (width c.size) (start c s).length (input c s) (scanner p c d) X

theorem leadAt (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (X : Wire.Film) (t : Nat) (i : Int) :
    (line p c d s X t).first 31 i=true ↔ ∃m,t=39*m ∧ i=Wire.pin m := by
  rw [line,(Wire.Train.other ..).2.1,
    (Wire.Train.exact (widthLarge c) (nonempty c s) _ _ _).lead,
    Wire.Train.paint,Wire.Train.lit]
  change (∃k q : Int,i= -18*k-1-18 ∧ (t:Int)=39*k+8+31+0*q) ↔ _
  constructor
  · rintro ⟨k,q,a,b⟩
    exact ⟨(k+1).toNat,by omega,by unfold Wire.pin;omega⟩
  rintro ⟨m,rfl,rfl⟩
  exact ⟨↑m-1,0,by unfold Wire.pin;omega,by omega⟩


theorem armAt (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (X : Wire.Film) (t : Nat) (i : Int) :
    arm c (line p c d s X t) i=true ↔
      ∃m,t=39*m ∧ i=Wire.pin m ∧ delivered p c d s X m=true := by
  rw [arm,Bool.and_eq_true,leadAt]
  have a (m : Nat) : Wire.pin m+1=Wire.contact m := by unfold Wire.pin Wire.contact;omega
  constructor
  · rintro ⟨⟨m,rfl,rfl⟩,v⟩
    rw [Wire.static,a] at v
    exact ⟨m,rfl,rfl,v⟩
  rintro ⟨m,rfl,rfl,h⟩
  rw [Wire.static,a]
  exact ⟨⟨m,rfl,rfl⟩,h⟩


end Rule30.Penta.Pitch
