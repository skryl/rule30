import Rule30.PentaPitchWireCapacity

/-! The sender cue is a fixed finite-state marker. Its location
and phase are independent of the delay, mask and source data. -/
namespace Rule30.Penta.Pitch.Wire
open Rule30.Penta.Slant.Difference.Input (Line)
open Rule30.Penta.Slant.Difference.Input.Rail (Trace cue whereAt spot phase head)
set_option Elab.async false

abbrev Film := Nat → Row
abbrev Bits := Nat → Bool

def line : Line := ⟨10,0,by decide⟩
def flag (z : Trace) (i : Int) := (z i).map Prod.snd
def here (t : Nat) := cue line t

theorem marked (t : Nat) (i : Int) :
    flag (here t) i=some 8 ↔ ∃k,t=send k ∧ i=pin k := by
  rw [flag,here,whereAt,spot]
  constructor
  · split
    · rename_i b
      intro v
      have e : t%39=8 := Option.some.inj v
      exact ⟨t/39,by unfold send;omega,by rw [b,head,pin];omega⟩
    simp
  rintro ⟨k,rfl,rfl⟩
  rw [if_pos (by unfold pin head send;omega)]
  change some (send k%39)=some 8
  unfold send;congr;omega

def western (mask : Bits) (i : Int) := mask ((-1-i).toNat/18)
def inject (D N : Nat) (mask : Bits) (z : Trace) (x : Row) (n : Int) : Bool :=
  let i := site D N n
  if tap D N n ∧ flag z i=some 8 then western mask i && x i else false
def voltage (mask : Bits) (x : Film) : Bits := fun k => mask k && x (send k) (pin k)

theorem static (mask : Bits) (k : Nat) : western mask (pin k)=mask k := by
  rw [western,show (-1-pin k).toNat/18=k by unfold pin;omega]

theorem periodic (mask : Bits) {P : Nat} (e : ∀k,mask (k+P)=mask k)
    (i : Int) (a : i≤ -1) : western mask (i-18*↑P)=western mask i := by
  rw [western,western,
    show (-1-(i-18*↑P)).toNat/18=(-1-i).toNat/18+P by omega,e]

theorem sends {D : Nat} (d : 3≤D) (N : Nat) (mask : Bits) (x : Film)
    (t : Nat) (n : Int) :
    inject D N mask (here t) (x t) n=true ↔
      ∃k,voltage mask x k=true ∧ t=send k ∧ n=index D N k := by
  simp only [inject,voltage]
  constructor
  · split
    · rename_i v
      obtain ⟨u,f⟩ := v
      obtain ⟨k,rfl,g⟩ := (marked _ _).mp f
      rw [g,static]
      exact fun y => ⟨k,y,rfl,(entrance d _ _ _).mp ⟨u,g⟩⟩
    simp
  rintro ⟨k,b,rfl,rfl⟩
  have a := (entrance d N k _).mpr rfl
  rw [if_pos ⟨a.1,(marked _ _).mpr ⟨k,rfl,a.2⟩⟩,a.2,static]
  exact b

end Rule30.Penta.Pitch.Wire
