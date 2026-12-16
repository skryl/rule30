import Rule30.DoubleRelayLampRun
import Rule30.DoubleTapePentFiveQuick

/-! Two equal nonzero labels followed by a different label delimit a
live report. The third reading uses the preceding seam. All-zero
triples give empty pulses instead, including the first drained pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {p : Mealy.Program} {s : Nat → State} {f : Nat → Bool}

def date (i : Nat) := 19698*i+14834

def head (b : Bool) (f : Nat → Bool) (t : Nat) :=
  ∃ x y, x≠0 ∧ x≠y ∧ read x y=b ∧
    FiveRead.short x f (t-8765) ∧ FiveRead.short x f (t-2199) ∧ FiveRead.quick y f t

theorem frames (h : FiveRead.View f (data p s)) (b : Bool) (t : Nat) :
    head b f t ↔ ∃ i,t=date i ∧ Badge.value (p i).emit (s i)=some b := by
  simp only [head,h.short,h.events,h.quick,date]
  constructor
  · rintro ⟨x,y,g,w,e,⟨j,U,W⟩,⟨k,l,m⟩,n,_,r,D⟩
    rw [show k=j+1 by omega] at m
    rw [show n=j+2 by omega] at D
    let i := j/3
    obtain ⟨c,a,z⟩ := triple p s i
    have q : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by unfold i;omega
    rcases q with q|q|q
    · rw [q,c] at W
      rw [q,z] at D
      refine ⟨i,by omega,?_⟩
      have v : (if code (p i) (s i)=0 then none else
          some (read (code (p i) (s i)) (last (p i) (s i))))=Badge.value (p i).emit (s i) :=
        (correct _ _).emit
      rw [←v,W,D,if_neg g,e]
    · rw [q,a] at W
      rw [q,z] at m
      have eq : code (p i) (s i)=last (p i) (s i) := W.trans m.symm
      have l := correct (p i).emit (s i)
      exact False.elim (g (W.symm.trans (l.first.mpr (l.sep.mp eq))))
    rw [show j+1=3*(i+1) by omega,(triple p s (i+1)).1] at m
    rw [show j+2=3*(i+1)+1 by omega,(triple p s (i+1)).2.1] at D
    exact False.elim (w (m.symm.trans D))
  rintro ⟨i,l,e⟩
  have v := correct (p i).emit (s i)
  have n : s i≠0 := by intro g;rw [Badge.value,if_pos g] at e;cases e
  have a := mt v.first.mp n
  have u := v.emit
  rw [if_neg a,e] at u
  obtain ⟨c,g,z⟩ := triple p s i
  exact ⟨_,_,a,mt v.sep.mp n,Option.some.inj u,⟨3*i,by omega,c⟩,
    ⟨3*i+1,by omega,g⟩,3*i+2,by omega,by omega,z⟩

def bell (f : Nat → Bool) (t : Nat) := FiveRead.quick 0 f t

theorem empty (h : FiveRead.View f (data p s)) (t : Nat) :
    bell f t ↔ ∃ j,0<j ∧ t=6566*j+1702 ∧ s (j/3)=0 := by
  simp only [bell,h.quick,vacant]

theorem complete (h : FiveRead.View f (data p s)) (t : Nat) :
    FiveRead.short 0 f t ↔ ∃ j,t=6566*j+6069 ∧ s (j/3)=0 := by
  simp only [h.short,h.events,vacant]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
