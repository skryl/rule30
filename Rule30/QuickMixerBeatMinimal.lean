import Rule30.QuickMixerBeatRead

/-! Every five-sample window occurs before the first pulse of the
reference row. Exactly one six-sample word is new. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000

private def matchAt (b : Bool) (t : Nat) :=
  if b then
    match t with
    | 98 => 85
    | 99 => 86
    | 100 => 12
    | 101 => 13
    | 102 => 29
    | _ => t
  else t

set_option maxHeartbeats 4000000 in
private theorem matchesAll : ∀b,∀t : Fin 108,
    matchAt b t.val<108 ∧ ∀i : Fin 6,
      tone b (t.val+i.val)≠beat (matchAt b t.val+i.val) ↔
        t.val=97 ∧ b=true ∧ i.val=5 := by
  decide +kernel

theorem before {s : Nat} (l : s<113) :
    trace (Delay.initial Delay.base) s=beat s := by
  have m : InBox Delay.base (rear false 0) := ⟨⟨39,by decide⟩,by decide +kernel⟩
  have q : Exact (Delay.initial Delay.base) := exactClock (wired (n:=1) period) m
  apply Classical.byContradiction
  intro a
  have e := (q _).mp a
  have p := e.phase
  obtain ⟨u,rfl⟩ : ∃u,s=u+5 := ⟨s-5,by omega⟩
  obtain ⟨i,f,w⟩ := (reference u).mp ((detector q u).mpr e)
  omega

variable {z : Row} (h : Exact z)
include h

theorem matchPrefix (s : Nat) :
    ∃r,r<108 ∧ ∀i : Fin 6,trace z (s+i.val)≠trace (Delay.initial Delay.base) (r+i.val)
      ↔ hears z s ∧ i.val=5 := by
  obtain ⟨b,a,p⟩ := view h s
  let t : Fin 108 := ⟨s%108,by omega⟩
  have e : hears z s ↔ t.val=97 ∧ b=true := by
    rw [detector h]
    constructor
    · intro m
      have := m.phase
      exact ⟨by unfold t;simp only;omega,a.mpr ⟨5,by omega,m⟩⟩
    rintro ⟨l,u⟩
    change s%108=97 at l
    obtain ⟨d,f,m⟩ := a.mp u
    have := m.phase
    rw [show d=5 by omega] at m
    exact m
  obtain ⟨l,m⟩ := matchesAll b t
  refine ⟨_,l,?_⟩
  intro i
  rw [before (by omega : matchAt b t.val+i.val<113),p,e,and_assoc]
  exact m i

theorem fiveSamples (D : (Fin 5 → Bool) → Prop) (s : Nat)
    (a : D (fun i => trace z (s+i.val))) :
    ∃r,r<108 ∧ D (fun i => trace (Delay.initial Delay.base) (r+i.val)) := by
  obtain ⟨r,l,p⟩ := matchPrefix h s
  refine ⟨r,l,?_⟩

  have q : (fun i : Fin 5 => trace z (s+i.val))=
      (fun i : Fin 5 => trace (Delay.initial Delay.base) (r+i.val)) := by
    funext i
    apply Classical.byContradiction
    intro u
    have g : i.val=5 := ((p ⟨i.val,by omega⟩).mp u).2
    omega
  exact q ▸ a

theorem uniqueWord (s : Nat) : hears z s ↔
    ¬∃r,r<108 ∧ ∀i : Fin 6,trace z (s+i.val)=trace (Delay.initial Delay.base) (r+i.val) := by
  constructor
  · rintro a ⟨r,l,p⟩
    have b : hears (Delay.initial Delay.base) r := fun i => (p i).symm.trans (a i)
    obtain ⟨k,u,g⟩ := (reference r).mp b
    omega
  intro a
  apply Classical.byContradiction
  intro q
  obtain ⟨r,l,p⟩ := matchPrefix h s
  exact a ⟨r,l,fun i => Classical.byContradiction fun e => q ((p i).mp e).1⟩

end Rule30.Quick.Seven.Mixer.Beat
