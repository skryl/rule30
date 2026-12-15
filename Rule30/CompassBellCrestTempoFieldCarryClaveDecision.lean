import Rule30.CompassBellCrestTempoFieldCarryClaveInput

/-! A two-sample oscillator test at site two detects the first marked generated command, on the ordinary orbit with no interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {r : Nat → Row} {w : Word} {t k j i : Nat}

theorem Driven.quiet (g : Driven r w) (h : Earlier w j) (l : t<answer j) :
    ¬loss r t := by
  rintro ⟨a,c⟩
  apply c
  exact (g j h).1 t 2 (by decide) l |>.trans
    ((steady t a).trans ((g j h).1 (t-14) 2 (by decide) (by unfold answer at l;omega)).symm)

theorem Driven.signal (g : Driven r w) (h : Earlier w j) :
    loss r (answer j) ↔ symbol w j=true := by
  by_cases l : j=0
  · subst j
    rw [loss]
    exact iff_of_false (fun a => (by decide : ¬14≤answer 0) a.1) (by simp [symbol])
  have a : 14≤answer j := by unfold answer tick;omega
  have c : r (answer j) 2=(run base (answer j) 2 ^^ symbol w j) := (g j h).2 2 (by decide)
  have b : r (answer j-14) 2=run base (answer j-14) 2 :=
    (g j h).1 _ 2 (by decide) (by unfold answer;omega)
  rw [loss,and_iff_right a,c,b,←steady _ a]
  cases run base (answer j) 2 <;> cases symbol w j <;> decide

theorem Driven.clean (g : Driven r w) (p : ∀i,i<j → ¬loss r (answer i)) :
    Earlier w j := by
  induction j with
  | zero => intro _ a;omega
  | succ j ih =>
    have a := ih (fun _ l => p _ (by omega))
    apply advance a
    cases b : symbol w j
    · rfl
    exact False.elim (p _ (by omega) ((g.signal a).mpr b))

theorem Driven.first (g : Driven r w) (t : Nat) :
    onset r t ↔ ∃j,t=answer j ∧ First w j := by
  constructor
  · rintro ⟨v,p⟩
    let i := (t+1)/14
    have a : Earlier w i := g.clean fun _ l => p _ (by unfold answer tick i at *;omega)
    have c : t=answer i := by
      have q : answer i≤t := Nat.le_of_not_gt (fun l => g.quiet a l v)
      unfold answer tick i at *;omega
    exact ⟨_,c,a,(g.signal a).mp (c ▸ v)⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨(g.signal h.1).mpr h.2,fun _ l => g.quiet h.1 l⟩

theorem least {P : Nat → Prop} (h : ∃j,P j) : ∃j,P j ∧ ∀i,i<j → ¬P i := by
  obtain ⟨j,p⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases b : ∃i,i<j ∧ P i
    · obtain ⟨i,l,q⟩ := b
      exact ih i l q
    exact ⟨_,p,fun i l q => b ⟨_,l,q⟩⟩

theorem Driven.complete (g : Driven r w) :
    Halts CTS.next marked (begin w) ↔ ∃t,loss r t := by
  constructor
  · intro a
    obtain ⟨u,q,c⟩ := least (P:=fun i => marked (go (begin w) i)) a
    obtain ⟨j,rfl,_⟩ := (occurrence w u).mp q
    have p := (firstMark w j).mpr ⟨q,c⟩
    exact ⟨_,((g.first _).mpr ⟨j,rfl,p⟩).1⟩
  intro a
  obtain ⟨u,p⟩ := least a
  obtain ⟨j,_,h⟩ := (g.first u).mp p
  exact ⟨_,((firstMark w j).mp h).1⟩

theorem encoded (w : Word) : Driven (run (code.row w)) w := by rw [launch];exact driven w

theorem correct (w : Word) :
    Halts CTS.next marked (begin w) ↔ rings (code.row w) := (encoded w).complete

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
