import Rule30.QuickMixerBeatClock

/-! Only the last six samples are needed. This detector is
independent of the command count, time, phase and other columns. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000

def hears (z : Row) (t : Nat) :=
  ∀i : Fin 6,trace z (t+i.val)=(0x27:Nat).testBit i.val

def tone (b : Bool) (t : Nat) := beat t ^^ (b && decide (t%108=102))

private theorem lookup : ∀b,∀t : Fin 108,
    (∀i : Fin 6,tone b (t.val+i.val)=(0x27:Nat).testBit i.val) ↔ b=true ∧ t.val=97 := by
  decide +kernel

variable {z : Row} (h : Exact z) {t : Nat}

theorem Changed.phase (m : Changed z t) : t%108=102 := by
  obtain ⟨k,e,_⟩ := m
  omega

include h in
theorem view (s : Nat) :
    ∃b,(b=true ↔ ∃d,d<6 ∧ Changed z (s+d)) ∧
      ∀i : Fin 6,trace z (s+i.val)=tone b (s%108+i.val) := by
  obtain ⟨b,g⟩ : ∃b : Bool,b=true ↔ ∃d,d<6 ∧ Changed z (s+d) := by
    by_cases a : ∃d,d<6 ∧ Changed z (s+d)
    · exact ⟨true,by simp [a]⟩
    exact ⟨false,by simp [a]⟩
  refine ⟨b,g,?_⟩
  intro i
  have e : Changed z (s+i.val) ↔ (b && decide ((s+i.val)%108=102))=true := by
    rw [Bool.and_eq_true,decide_eq_true_iff,g]
    constructor
    · intro p
      exact ⟨⟨_,i.isLt,p⟩,p.phase⟩
    rintro ⟨⟨j,l,m⟩,c⟩
    have := m.phase
    rw [show i.val=j by omega]
    exact m
  have u := (h _).trans e
  rw [tone,show beat (s%108+i.val)=beat (s+i.val) by
    unfold beat;rw [show (s%108+i.val)%108=(s+i.val)%108 by omega],
    show (s%108+i.val)%108=(s+i.val)%108 by omega]
  generalize trace z (s+i.val)=p at *
  generalize beat (s+i.val)=q at *
  generalize (b && decide ((s+i.val)%108=102))=v at *
  cases p <;> cases q <;> cases v <;> simp_all

include h in
theorem detector (s : Nat) : hears z s ↔ Changed z (s+5) := by
  obtain ⟨b,a,p⟩ := view h s
  unfold hears
  simp only [p]
  rw [lookup b ⟨s%108,by omega⟩,a]
  change (∃d,d<6 ∧ Changed z (s+d)) ∧ s%108=97 ↔ _
  constructor
  · rintro ⟨⟨d,l,g⟩,q⟩
    have := g.phase
    have : d=5 := by omega
    exact this ▸ g
  intro m
  have := m.phase
  exact ⟨⟨5,by omega,m⟩,by omega⟩

include h in
theorem perpetual :
    (∀t,trace z t=beat t) ↔ flag z 0=false ∧ ∀k,input z k=false := by
  constructor
  · intro p
    have n (k : Nat) : ¬Heard z k :=
      fun a => (h _).mpr ⟨k,rfl,a⟩ (p _)
    exact ⟨Bool.eq_false_iff.mpr (fun q => n 0 (.inl q)),
      fun k => Bool.eq_false_iff.mpr (fun q => n k (.inr ⟨k,by omega,q⟩))⟩
  rintro ⟨a,b⟩ t
  apply Classical.byContradiction
  intro m
  obtain ⟨k,_,q⟩ := (h t).mp m
  simp [Heard,a,b] at q

end Rule30.Quick.Seven.Mixer.Beat
