import Rule30.QuickMixer

/-!
The autonomous sampler is silent on both command detectors.
Its final 30 ticks also serve as an input stage.
-/
namespace Rule30.Quick.Seven.Mixer
open Lifetime (Box InBox storeBit)
open Sampler (front rear front_step rear_step rest resume)

private abbrev Muted (s : Box) :=
  ∀ i : Fin s.size, s.get i.val%32≠16 ∧ s.get i.val%32≠3

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem mute1 : ∀ v : Bool, ∀ d : Fin 24, Muted (front v d.val) := by
  decide +kernel

private theorem mute2 : ∀ v : Bool, ∀ d : Fin 30, Muted (rear v d.val) := by
  decide +kernel

private theorem quiet {s : Box} {x : Nat} (h : InBox x s) (m : Muted s) (b : Bool) :
    x%32≠code b := by
  obtain ⟨i,e⟩ := h
  rw [←show x%65536%32=x%32 by omega,e]
  cases b
  · exact (m i).1
  · exact (m i).2

variable {v : Bool} {x : Nat}

theorem prep (h : InBox x (rear v 0)) :
    Decade.Accepts x rest 30 ∧ Good v (resume x) ∧
      ∀ b d, d<30 → Decade.word x rest d%32≠code b := by
  have a (d : Nat) (l : d≤30) : InBox (Decade.word x rest d) (rear v d) := by
    induction d with
    | zero => exact h
    | succ d ih => exact (rear_step (ih (by omega)) l).2
  refine ⟨fun d l => (rear_step (a d (by omega)) l).1,?_,
    fun b d l => quiet (a d (by omega)) (mute2 v ⟨d,l⟩) b⟩
  have p := a 30 (by decide)
  rw [Sampler.rear_end] at p
  exact p

theorem split (x d : Nat) :
    Sampler.word x (24+d)=Decade.word (Sampler.word x 24) rest d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ,Sampler.word,Decade.word,Decade.word]
    rw [Sampler.word] at ih
    rw [ih]
    rfl

theorem sample (h : Good v x) : Contract .sample v x := by
  have g (d : Nat) (l : d≤24) := (Sampler.checked h d l).1
  have w := Sampler.merge (g 24 (by decide)) (Sampler.output x)
  rw [show storeBit (Sampler.word x 24) (Sampler.output x)=Sampler.word x 24 by
    rw [storeBit,Sampler.output,if_pos rfl]] at w
  have p := prep w
  refine ⟨?_,?_,?_⟩
  · intro d l
    change Decade.Matches (Sampler.schedule d) (Sampler.word x d)
    by_cases e : d<24
    · exact (front_step (g d (by omega)) e).1
    obtain ⟨j,rfl⟩ : ∃ j, d=24+j := ⟨d-24,by omega⟩
    rw [split]
    exact p.1 j (by omega)
  · change Good (Sampler.nor v (Sampler.operand x)) (Sampler.word x (24+30))
    rw [split,←(Sampler.word_gate h).2.2]
    exact p.2.1
  intro b t l
  have y : Sampler.word x t%32≠code b := by
    by_cases e : t<24
    · exact quiet (g t (by omega)) (mute1 v ⟨t,e⟩) b
    obtain ⟨j,rfl⟩ : ∃ j, t=24+j := ⟨t-24,by omega⟩
    rw [split]
    exact p.2.2 b _ (by omega)
  exact ⟨fun q => False.elim (y q),fun q => nomatch q.1⟩

end Rule30.Quick.Seven.Mixer
