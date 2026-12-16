import Rule30.PentaPitchWireMarker

/-! One auxiliary shift, with a local positive injection at the
moving tap. The wire starts empty. -/
namespace Rule30.Penta.Pitch.Wire
open Rule30.Penta.Slant.Difference.Input.Rail (Trace)
set_option Elab.async false

def relay (D N : Nat) (mask : Bits) (z : Trace) (x w : Row) : Row :=
  fun n => w (n+1) || inject D N mask z x (n+1)

def wire (D N : Nat) (mask : Bits) (x : Film) : Film
  | 0 => fun _ => false
  | t+1 => relay D N mask (here t) (x t) (wire D N mask x t)

def Flying (D N j t : Nat) (n : Int) :=
  send j<t ∧ ↑t+n=21*↑(target D N j)

def value (D N : Nat) (mask : Bits) (x : Film) : Bits :=
  fun m => wire D N mask x (39*m) (contact m)

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (mask : Bits) (x : Film)

theorem unique {j k : Nat} (d : 3≤D) (e : target D N j=target D N k) : j=k := by
  have f := Nat.eq_of_mul_eq_mul_left (show 0<D by omega) e
  omega

include d h
theorem shifts (j t : Nat) (n : Int) :
    Flying D N j (t+1) n ↔ Flying D N j t (n+1) ∨
      t=send j ∧ n+1=index D N j := by
  have := (duration d h j).1
  unfold Flying;omega

theorem transported (t : Nat) (n : Int) :
    wire D N mask x t n=true ↔ ∃j,voltage mask x j=true ∧ Flying D N j t n := by
  induction t generalizing n with
  | zero => simp [wire,Flying]
  | succ t ih =>
    simp only [wire,relay,Bool.or_eq_true,ih,sends d,shifts d h]
    constructor
    · rintro (⟨j,b,u⟩|⟨j,b,u⟩)
      · exact ⟨j,b,Or.inl u⟩
      exact ⟨j,b,Or.inr u⟩
    rintro ⟨j,b,u|u⟩
    · exact Or.inl ⟨j,b,u⟩
    exact Or.inr ⟨j,b,u⟩

theorem literal {j t : Nat} {n : Int} (f : Flying D N j t n) :
    wire D N mask x t n=voltage mask x j := by
  apply Bool.eq_iff_iff.mpr
  rw [transported d h]
  constructor
  · rintro ⟨k,y,u⟩
    rwa [unique d (show target D N k=target D N j by unfold Flying at f u;omega)] at y
  exact fun b => ⟨j,b,f⟩

theorem reaches (k : Nat) :
    value D N mask x (D*(k+N))=voltage mask x k :=
  literal d h mask x ⟨(duration d h _).2,by unfold contact target;omega⟩

theorem sole (m : Nat) :
    value D N mask x m=true ↔
      ∃k,voltage mask x k=true ∧ m=D*(k+N) := by
  rw [value,transported d h]
  constructor
  · rintro ⟨j,b,u⟩
    exact ⟨j,b,by unfold Flying contact target at u;omega⟩
  rintro ⟨j,b,rfl⟩
  exact ⟨j,b,(duration d h _).2,by unfold contact target;omega⟩

end Rule30.Penta.Pitch.Wire
