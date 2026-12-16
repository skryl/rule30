import Rule30.PentaTollSwiftToken
import Rule30.PentaTollEyeOrder

/-! A token input and a possibly different labeling of the
raw output. These labels come from a fixed periodic table. -/
namespace Rule30.Penta.Toll.Swift
open Eye (record names merge Busy generation)
open Pitch (slide strip)
set_option Elab.async false

structure Flow (Q : Type) where
  p : Counter.Program Q
  s : Two.Config Q
  width : Nat
  input : Nat → Triad.Token Q
  output : Nat → Triad.Token Q
  incoming : Nat → Bool
  outgoing : Nat → Bool
  phase : Nat → Bool
  report : Nat → Bool

namespace Flow
variable {Q : Type} (f : Flow Q)

def inlet := names f.input f.incoming
def got := record f.input f.incoming
def gave := record f.output f.outgoing
def hears (j n : Nat) := ∃i,j≤i ∧ i<j+n ∧ f.report i=true
def Cut (k j : Nat) := f.got 0 j=Triad.beginAt f.s++f.gave 0 k
def Ordered := ∀k,∃j,f.Cut k j

structure Consistent : Prop where
  zero : f.phase 0=false
  delta : ∀j,Pitch.shift f.p (f.phase j) (f.inlet j)=f.phase (j+1)
  write : ∀j,f.gave (f.width*j) f.width=Pitch.emit f.p (f.phase j) (f.inlet j)
  report : ∀j,Pitch.alarm f.p (f.phase j) (f.inlet j)=f.report j

theorem hearStep (j n : Nat) :
    f.hears j (n+1) ↔ f.report j=true ∨ f.hears (j+1) n := by
  constructor
  · rintro ⟨i,l,g,a⟩
    by_cases e : i=j
    · exact .inl (e ▸ a)
    exact .inr ⟨i,by omega,by omega,a⟩
  rintro (a|⟨i,l,g,a⟩)
  · exact ⟨j,Nat.le_refl _,by omega,a⟩
  exact ⟨i,by omega,by omega,a⟩

theorem gaveStep (j n : Nat) :
    f.gave (f.width*j) (f.width*(n+1))=
      f.gave (f.width*j) f.width ++ f.gave (f.width*(j+1)) (f.width*n) := by
  rw [gave,Nat.mul_add,Nat.mul_one,Nat.add_comm (f.width*n),Eye.merge,Nat.mul_succ]

variable {f}

theorem Consistent.readStep (e : f.Consistent) (j n : Nat) :
    Triad.read f.p (f.phase j) (f.got j (n+1))=
      let r := Triad.read f.p (f.phase (j+1)) (f.got (j+1) n)
      ⟨r.last,Pitch.emit f.p (f.phase j) (f.inlet j) ++ r.out,
        Pitch.alarm f.p (f.phase j) (f.inlet j) || r.high⟩ := by
  change Triad.read _ _ (strip (f.inlet j :: slide f.inlet (j+1) n))=_
  rw [Pitch.begin,e.delta]
  rfl

theorem Consistent.sweep (e : f.Consistent) (j n : Nat) :
    let r := Triad.read f.p (f.phase j) (f.got j n)
    r.last=f.phase (j+n) ∧
    r.out=f.gave (f.width*j) (f.width*n) ∧
    (r.high=true ↔ f.hears j n) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.mul_zero]
    refine ⟨rfl,rfl,?_⟩
    simp [hears,got,record,slide,strip,Triad.read]
    intros;omega
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (j+1)
    rw [e.readStep,hearStep,gaveStep,e.write,e.report]
    dsimp only
    rw [a,b,Bool.or_eq_true,c,show j+1+n=j+(n+1) by omega]
    simp

end Flow
end Rule30.Penta.Toll.Swift
