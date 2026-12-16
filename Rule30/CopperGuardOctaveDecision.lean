import Rule30.CopperGuardOctaveRun

/-! The first two low phases settle the adjacent-zero question.
If neither reports, the previously unrestricted prefix has become
an indefinitely reusable Quick register. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false


def wait (p : Nat) := 7-p%8
def verdict (x : Row) (p : Nat) : Option Nat :=
  let d := wait p
  let y := run x d
  if y 1 then some (d+1) else if delay y then some (d+9) else none

variable {x : Row} {p d t : Nat}

theorem Stable.extend (h : Stable x p d) (v : Stable (run x d) (p+d) t) :
    Stable x p (d+t) := by
  intro i l
  by_cases u : i≤d
  · exact h _ u
  have r := v (i-d) (by omega)
  rwa [←run_add,Nat.add_assoc p,show d+(i-d)=i by omega] at r

theorem Stable.later (h : Stable x p d) (v : FirstPair (run x d) 0 t) :
    FirstPair x 0 (d+t) := by
  refine ⟨shift v.1,?_⟩
  intro i l r
  by_cases u : i≤d
  · exact h.clean u r
  apply v.2 (i-d) (by omega)
  obtain ⟨_,e,k⟩ := r
  rw [Pair,←run_add,←run_add,show d+(i-d-1)=i-1 by omega,show d+(i-d)=i by omega]
  exact ⟨by omega,e,k⟩

theorem Stable.forever (h : Stable x p d) (v : Quiet (run x d)) : Quiet x := by
  intro t r
  by_cases u : t≤d
  · exact h.clean u r
  apply v (t-d)
  obtain ⟨_,e,k⟩ := r
  rw [Pair,←run_add,←run_add,show d+(t-d-1)=t-1 by omega,show d+(t-d)=t by omega]
  exact ⟨by omega,e,k⟩

theorem Cap.immediate (h : Cap x 7) (v : x 1=true) : FirstPair x 0 1 :=
  ⟨h.first (by decide) v,fun _ u e => by have := e.1;omega⟩

theorem Cap.returning (h : Cap x 7) (v : x 1=false) :
    Stable x 7 8 ∧ run x 8 1=delay x := by
  have b : Stable x 7 8 := by
    apply h.stable
    intro i l e
    rw [show i=0 by omega]
    exact v
  refine ⟨b,?_⟩
  cases e : delay x
  · exact (masks _).1.mp (safeLow.apply b ((masks x).2.2.2.1.mpr ⟨v,e⟩))
  exact (masks _).2.1.mp (pendingHigh.apply b ((masks x).2.2.1.mpr ⟨v,e⟩))

theorem Cap.second (h : Cap x 7) (v : x 1=false) (e : delay x=true) :
    FirstPair x 0 9 := by
  obtain ⟨b,k⟩ := h.returning v
  exact b.event (by decide) (k.trans e)

theorem Cap.enter (h : Cap x 7) (v : x 1=false) (e : delay x=false) :
    Quiet x ∧ Armed (run x 9) := by
  have g := (h.returning v).2.trans e
  have b : Stable x 7 9 := by
    apply h.stable
    intro i l w
    rcases (show i=0 ∨ i=8 by omega) with rfl|rfl
    · exact v
    exact g
  have k := safeReady.apply b ((masks x).2.2.2.1.mpr ⟨v,e⟩)
  have r : Armed (run x 9) :=
    ⟨(b 9 (by decide)).phase (by decide),(masks _).2.2.2.2.1.mp k⟩
  exact ⟨b.forever r.quiet,r⟩

theorem Cap.opening (h : Cap x p) : Stable x p (wait p) ∧ Cap (run x (wait p)) 7 := by
  have r : Stable x p (wait p) := h.stable (by unfold wait;intro i l v;omega)
  exact ⟨r,(r _ (Nat.le_refl _)).phase (by unfold wait;omega)⟩

def Result (x : Row) (p : Nat) : Option Nat → Prop
  | some t => FirstPair x 0 t
  | none => Quiet x ∧ Armed (run x (wait p+9))

theorem Cap.decision (h : Cap x p) : Result x p (verdict x p) := by
  obtain ⟨b,r⟩ := h.opening
  simp only [verdict]
  cases u : run x (wait p) 1 with
  | true => exact b.later (r.immediate u)
  | false =>
    cases v : delay (run x (wait p))
    · obtain ⟨y,z⟩ := r.enter u v
      exact ⟨b.forever y,by rw [run_add];exact z⟩
    exact b.later (r.second u v)

theorem exactTime (h : Cap x p) : FirstPair x 0 t ↔ verdict x p=some t := by
  have b := h.decision
  cases e : verdict x p with
  | none =>
    rw [e,Result] at b
    exact ⟨fun v => False.elim (b.1 _ v.1),fun z => by contradiction⟩
  | some k =>
    rw [e,Result] at b
    exact ⟨fun v => congrArg some (unique b v),fun z => Option.some.inj z ▸ b⟩

theorem silent (h : Cap x p) : Quiet x ↔ verdict x p=none := by
  have b := h.decision
  cases e : verdict x p with
  | none =>
    rw [e,Result] at b
    exact ⟨fun _ => rfl,fun _ => b.1⟩
  | some k =>
    rw [e,Result] at b
    exact ⟨fun v => False.elim (v _ b.1),fun z => by contradiction⟩

theorem automatic (h : Cap x p) (q : Quiet x) : Armed (run x (wait p+9)) := by
  have b := h.decision
  rw [(silent h).mp q,Result] at b
  exact b.2

end Rule30.Copper.GuardOctave
