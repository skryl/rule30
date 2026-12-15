import Rule30.QuickMixerBeatOpen

/-! A real operand comes from site 10 every 108 ticks. The
six samples at site 1 end 53 ticks after the operand. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000

variable {z : Row} (g : installed z)
include g

theorem initial : flag z 0=false := by
  obtain ⟨x,m,c⟩ := imitate g 37
  rw [flag,bound c _ _ (by decide)]
  exact (start (rail watch 1 0) m).2.2.1

theorem inStep :
    (∀t,trace z t=beat t) ↔ ∀k,input z k=false := by
  rw [perpetual (openClock g)]
  exact ⟨And.right,fun a => ⟨initial g,a⟩⟩

theorem reads (s : Nat) :
    hears z s ↔ ∃j k,j≤k ∧ s=97+108*k ∧ input z j=true := by
  rw [full (openClock g)]
  constructor
  · rintro ⟨k,e,p|⟨j,l,b⟩⟩
    · rw [initial g] at p
      contradiction
    exact ⟨j,k,l,e,b⟩
  rintro ⟨j,k,l,e,b⟩
  exact ⟨k,e,.inr ⟨j,l,b⟩⟩

theorem silent : (∀s,¬hears z s) ↔ ∀j,input z j=false := by
  constructor
  · intro a j
    exact Bool.eq_false_iff.mpr fun b =>
      a _ ((reads g _).mpr ⟨j,j,Nat.le_refl _,rfl,b⟩)
  intro a s b
  obtain ⟨j,_,_,_,m⟩ := (reads g s).mp b
  rw [a j] at m
  contradiction

theorem repeatAfter {k : Nat} (high : input z k=true) (low : ∀i,i<k → input z i=false)
    (s : Nat) : hears z s ↔ ∃d,s=49+108*k+48+108*d := by
  rw [first (openClock g) (initial g) high low]
  constructor
  · rintro ⟨j,l,e⟩
    exact ⟨j-k,by omega⟩
  rintro ⟨d,e⟩
  exact ⟨k+d,by omega,by omega⟩

theorem between {k : Nat} (high : input z k=true) (low : ∀i,i<k → input z i=false)
    (t : Nat) : trace z t≠beat t ↔ ∃d,t=49+108*k+53+108*d := by
  rw [openClock g t]
  by_cases a : t<5
  · exact iff_of_false (by rintro ⟨i,e,_⟩;omega) (by rintro ⟨d,e⟩;omega)
  obtain ⟨s,rfl⟩ : ∃s,t=s+5 := ⟨t-5,by omega⟩
  rw [←detector (openClock g),repeatAfter g high low]
  exact exists_congr fun d => by omega

end Rule30.Quick.Seven.Mixer.Beat
