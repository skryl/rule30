import Rule30.LampStopQuintWakeMeetDecision

/-!
The output word has a unique possible first date. Earlier windows
agree with the quiet run through the penultimate sample of the
positive report, even during the interaction with the moving pair.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open HiddenTile.Restart (Past Bar)
open Act (Op eval)
variable {T k : Nat}

theorem equalEarly (l : t<182) : trace c t=trace false t :=
  (by decide +kernel : ∀b,∀j : Fin 182,trace b j.val=trace false j.val) c ⟨t,l⟩

theorem AtPort.before (h : AtPort x T c) (u : Nat) (l : u<194) :
    run (close T x) (T-12+u) 0=wave u := by
  have z := h.space
  rw [wave]
  split
  · rw [front (by unfold cutoff;omega),h.clock _ (by omega),
      Beat.normal,Beat.normal,show (T-12+u)%12=u%12 by have := h.phase;omega]
  rw [if_pos (by omega),front (by unfold cutoff;omega),show T-12+u=T+(u-12) by omega,
    h.observed (by omega),equalEarly (by omega)]

theorem AtPort.early (h : AtPort x T c) (l : t<T+172) :
    ¬hit (fun u => run (close T x) u 0) t := by
  intro g
  have z := h.space
  by_cases p : t<T-12
  · apply still t
    intro i
    have e := g i
    dsimp only at e
    rwa [front (by unfold cutoff;omega),h.clock _ (by omega)] at e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  apply never u
  intro i
  have e := g i
  dsimp only at e
  rwa [Nat.add_assoc,h.before _ (by omega)] at e

def First (x : Row) (t : Nat) :=
  hit (fun u => run x u 0) t ∧ ∀s<t,¬hit (fun u => run x u 0) s

theorem AtPort.event (h : AtPort x T c) :
    First (close T x) t ↔ c=true ∧ t=T+172 := by
  constructor
  · intro p
    have e := h.signal.mp ⟨_,p.1⟩
    have q : ¬t<T+172 := fun l => h.early l p.1
    subst c
    have z : ¬T+172<t := fun l => p.2 _ l h.accept
    exact ⟨rfl,by omega⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨h.accept,fun _ l => h.early l⟩

theorem firstReport (h : 19≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k) :
    First (cpu m k f g b c) t ↔
    eval g b (eval f b c)=true ∧ t=finish m+180*k+172 :=
  (delivers h f g b c l).event

end Rule30.LampStop.Quint.Wake.Meet.Filter
