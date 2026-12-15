import Rule30.HiddenTileIvyDetector

/-! No uncontrolled gap can forge a report. The recovery uses
the observed word alone and applies from tick zero forever. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older)
open Twig (Feed Strike)

variable {r : Nat → Row} {b : Nat → Slot} {t k : Nat}

theorem Signals.lateJump (g : Signals r b) (k : Nat) :
    ∃v,18<v ∧ v≤65 ∧ jump r (anchor k+v) := by
  cases h : older (b k)
  · refine ⟨65,by decide,by decide,(g.jumpAt _ _ (by decide)).mpr ?_⟩
    simp [pulseAt,h]
  refine ⟨31,by decide,by decide,(g.jumpAt _ _ (by decide)).mpr ?_⟩
  simp [pulseAt,h]

theorem Signals.locate (g : Signals r b) (w : fires r probe t) :
    ∃k u,t+13=anchor k+u ∧ 18<u ∧ u≤152899 := by
  have l : gate≤t+13 := by
    apply Classical.byContradiction
    intro e
    have h := g.tickFive 0
    exact w.quiet _ (by unfold anchor;omega) (by unfold anchor gate period;omega) h
  let k := (t+13-gate)/period
  let u := t+13-anchor k
  have q : t+13=anchor k+u ∧ u<194945 := by
    unfold u k anchor period
    unfold gate at *
    omega
  refine ⟨k,u,q.1,?_,?_⟩
  · obtain ⟨v,p,a,c⟩ := g.lateJump k
    exact Classical.byContradiction (fun e => w.quiet _ (by omega) (by omega) c)
  have e : anchor (k+1)=anchor k+194945 := by unfold anchor period;omega
  exact Classical.byContradiction (fun a =>
    w.quiet _ (by omega) (by omega) (g.tickFive (k+1)))

theorem Signals.decode (g : Signals r b) (t : Nat) :
    fires r probe t ↔ ∃k,t=anchor k+18 ∧ older (b k)=true := by
  constructor
  · intro w
    obtain ⟨k,u,p,l,a⟩ := g.locate w
    have c := (w.jumps 13 (by decide)).mpr (Or.inr rfl)
    have e := (w.jumps 0 (by decide)).mpr (Or.inl rfl)
    rw [p,g.jumpAt _ _ a] at c
    rw [show t+0=anchor k+(u-13) by omega,g.jumpAt _ _ (by omega)] at e
    have r : u=31 := by unfold pulseAt at c e;omega
    refine ⟨k,by omega,?_⟩
    simpa [pulseAt,r] using c
  rintro ⟨k,rfl,h⟩
  exact g.accepts h

variable {x : Row} {f : Feed} {i : Slot} {n d j : Nat}

theorem Aligned.detect (g : Aligned x f n i) (t : Nat) :
    fires (run x) probe t ↔ ∃k,t=anchor k+18 ∧ marked x k := by
  simp only [g.signals.decode, g.occupied]

theorem Aligned.changed (g : Aligned x f n i) (a : marked x k) (s : Strike d j) (t : Nat) :
    fires (edit x k d j) probe t ↔ ∃u,t=anchor u+18 ∧ older (updated f n i k u)=true :=
  (g.revised a s).decode t

theorem Aligned.removed (g : Aligned x f n i) (a : marked x k) (s : Strike d j) :
    fires (run x) probe (anchor k+18) ∧ ¬fires (edit x k d j) probe (anchor k+18) := by
  refine ⟨(g.detect _).mpr ⟨k,rfl,a⟩,?_⟩
  intro h
  obtain ⟨u,e,b⟩ := (g.changed a s _).mp h
  have z : k=u := by unfold anchor period at e;omega
  rw [←z,updated,if_neg (by omega),if_pos rfl,Willow.pair.left] at b
  contradiction

end Rule30.HiddenTile.Ivy
