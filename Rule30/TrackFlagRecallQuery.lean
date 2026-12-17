import Rule30.TrackFlagRecallBlock

/-! A report is possible only at the payload time of the final
epoch in a block. The clock identifies those ticks in advance.
All other answers are immediate. -/
namespace Rule30.TrackPairRead.Recall
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag.Slate
open TrackFlag.Glide (P)
open TrackFlag.Walk (epoch)
open TrackFlag.Slate.Shift (strobe)
open Solo (Stamp view finish input)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {e t : Nat} {w : Word}

def slot (e : Nat) := e%width e
def base (e : Nat) := e-slot e

def due (p : CTS.Program) (t : Nat) :=
  enabled (P p) (epoch p t) ∧ slot (epoch p t)+1=width (epoch p t) ∧
    t=finish p (epoch p t)+6

instance (p : CTS.Program) (t : Nat) : Decidable (due p t) := by
  unfold due;infer_instance

def query (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  let e := epoch p t
  if due p t then emit p (trial p f) (base e) (slot e) else false

theorem index (e : Nat) : base e+slot e=e :=
  Nat.sub_add_cancel (Nat.mod_le _ _)

theorem location (g : enabled (P p) e) :
    block (P p) (base e) ∧ slot e<width (base e) ∧ width e=width (base e) := by
  obtain ⟨a,b,l,h⟩ := cover g
  have m : e-a<width a := by omega
  obtain ⟨_,s,_,_,_,d⟩ := stable b m
  rw [Nat.add_sub_of_le l] at s d
  have z : slot e=e-a := d
  have u : base e=a := by unfold base;omega
  rw [u]
  exact ⟨b,by omega,congrArg span s⟩

theorem finalSlot (h : alarm p (P p) w e=true) : slot e+1=width e := by
  obtain ⟨g,k⟩ := confirmed h
  obtain ⟨b,l,u⟩ := location g
  have r : ask (base e)=body w := (stable b l).2.2.2.1.symm.trans (by rw [index];exact k)
  rw [u]
  exact ((event p b r l).mp (by rw [index];exact h)).1

theorem atTick (s : Stamp p) (w : Word) (t : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    query p f t=Solo.hit p f t := by
  have q : input (strobe p)=view p := by funext x j;rw [input,Solo.addressCorrect];rfl
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [Solo.atTick s,q]
  dsimp only [query]
  by_cases h : due p t
  · obtain ⟨b,l,_⟩ := location h.1
    rw [if_pos h,exact s w b l,index]
    refine ⟨fun d => ⟨_,h.2.2,d⟩,?_⟩
    rintro ⟨i,k,d⟩
    rw [k,Solo.appointed]
    exact d
  rw [if_neg h]
  refine ⟨fun x => False.elim (Bool.false_ne_true x),?_⟩
  rintro ⟨i,k,d⟩
  apply False.elim
  apply h
  unfold due
  rw [k,Solo.appointed]
  exact ⟨(confirmed d).1,finalSlot d,rfl⟩

end Rule30.TrackPairRead.Recall
