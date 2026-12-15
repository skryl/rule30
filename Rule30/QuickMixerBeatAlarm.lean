import Rule30.QuickMixerBeatWord

/-! Same outputs as the spatial detector on every tick. The
six-sample report is already as short as possible if the detector
must answer immediately at the first changed bit. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000

variable {z : Row} (h : Exact z)

include h in
theorem full (s : Nat) :
    hears z s ↔ ∃k,s=97+108*k ∧ Heard z k := by
  rw [detector h]
  constructor
  · rintro ⟨k,e,p⟩
    exact ⟨k,by omega,p⟩
  rintro ⟨k,e,p⟩
  exact ⟨k,by omega,p⟩

include h in
theorem spatial (m : Execution watch z) (s : Nat) :
    hears z s ↔ (mark false).fires (run z (s+4)) := by
  rw [full h,m.alarm]
  constructor
  · rintro ⟨k,e,p⟩
    exact ⟨k,by omega,p⟩
  rintro ⟨k,e,p⟩
  exact ⟨k,by omega,p⟩

include h in
theorem rise {t : Nat} (a : Changed z t) :
    beat t=false ∧ trace z t=true := by
  have e : beat t=false := by rw [beat,a.phase];rfl
  have g := (h t).mpr a
  rw [e] at g
  exact ⟨e,by simpa using g⟩

include h in
theorem earlier : ∀i : Fin 5, trace z (85+i.val)=(0x27:Nat).testBit (1+i.val) := by
  intro i
  have a : trace z (85+i.val)=beat (85+i.val) := by
    apply Classical.byContradiction
    intro e
    obtain ⟨k,u,_⟩ := (h _).mp e
    omega
  rw [a]
  exact (show ∀j : Fin 5,beat (85+j.val)=(0x27:Nat).testBit (1+j.val) by decide +kernel) i

include h in
theorem five {s : Nat} (a : hears z s) (D : (Fin 5 → Bool) → Prop) :
    89<s+5 ∧
    (D (fun i => trace z (s+1+i.val)) ↔ D (fun i => trace z (85+i.val))) := by
  obtain ⟨k,e,_⟩ := (full h s).mp a
  refine ⟨by omega,?_⟩
  apply iff_of_eq
  apply congrArg D
  funext i
  rw [Nat.add_assoc,earlier h]
  exact a ⟨1+i.val,by omega⟩

include h in
theorem first {k : Nat} (base : flag z 0=false)
    (a : input z k=true) (quiet : ∀j,j<k → input z j=false) (s : Nat) :
    hears z s ↔ ∃j,k≤j ∧ s=97+108*j := by
  rw [full h]
  constructor
  · rintro ⟨j,e,p|⟨u,l,m⟩⟩
    · rw [base] at p
      contradiction
    have : ¬u<k := by intro v;rw [quiet u v] at m;contradiction
    exact ⟨j,by omega,e⟩

  rintro ⟨j,l,e⟩
  exact ⟨j,e,.inr ⟨k,l,a⟩⟩

theorem delayed {x k : Nat} (a : x%65536=39592)
    (b : ∀t, (mark false).fires (run (Delay.initial x) t) ↔
      ∃i,k≤i ∧ t=101+108*i) (s : Nat) :
    hears (Delay.initial x) s ↔ ∃i,k≤i ∧ s=97+108*i := by
  have m : InBox x (rear false 0) :=
    ⟨⟨39,by decide⟩,a.trans (by decide +kernel)⟩
  have w := wired (n:=1) period
  have r : hears (Delay.initial x) s ↔ (mark false).fires (run (Delay.initial x) (s+4)) :=
    spatial (exactClock w m) (execute w m) s
  rw [r,b]
  constructor
  · rintro ⟨i,l,e⟩
    exact ⟨i,l,by omega⟩
  rintro ⟨i,l,e⟩
  exact ⟨i,l,by omega⟩

theorem reference (s : Nat) :
    hears (Delay.initial Delay.base) s ↔ ∃i,29≤i ∧ s=97+108*i :=
  delayed (by decide) Delay.unchanged s

theorem replacement (j : Fin 29) (s : Nat) :
    hears (Delay.initial (Delay.replacement j)) s ↔ ∃i,j.val≤i ∧ s=97+108*i :=
  delayed ((show ∀u : Fin 29,(Delay.replacement u)%65536=39592 by decide +kernel) j)
    (Delay.changed j) s

end Rule30.Quick.Seven.Mixer.Beat
