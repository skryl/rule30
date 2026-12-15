import Rule30.DoubleTapeProbeSevenWrite

/-! All three short writes at a positive opening reappear on the
very same three rays 1,551,360 ticks later. The corresponding
zero formula holds for every continuation above the marker. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Seven
open Ruler
set_option Elab.async false

variable {x : Row} {m n : Nat}

theorem low.cycle (m : Nat) : low (m%8)=low m := by
  unfold low
  apply decide_eq_decide.mpr
  omega

theorem mid.cycle (m : Nat) : mid (m%8)=mid m := by
  unfold mid
  apply decide_eq_decide.mpr
  omega

theorem top.cycle (m : Nat) : top (m%8)=top m := by
  rw [top,top,mid.cycle,show m%8/4%2=m/4%2 by omega]

private theorem jump (m : Nat) :
    low (m+3)=first (low m) false ∧
    mid (m+3)=(mid m ^^ low (m+3)) ∧
    top (m+3)=last (low m) (mid m) (top m) false := by
  have f : ∀ j : Fin 8,
      low (j.val+3)=first (low j.val) false ∧
      mid (j.val+3)=(mid j.val ^^ low (j.val+3)) ∧
      top (j.val+3)=last (low j.val) (mid j.val) (top j.val) false := by decide +kernel
  have v := f ⟨m%8,by omega⟩
  dsimp only at v
  rw [low.cycle,mid.cycle,top.cycle,
    ←low.cycle (m%8+3),←mid.cycle (m%8+3),←top.cycle (m%8+3),
    Nat.mod_add_mod,low.cycle,mid.cycle,top.cycle] at v
  exact v

theorem Ready.terminal (h : Ready x m 0) :
    frame x 20 (-12)=x (-12) ∧
    frame x 22 (-16)=(x (-16) ^^ x (-12)) ∧
    frame x 21 (-17)=(x (-17) ^^ x (-12)) := by
  have q := h.signal
  rw [h.raw.1,h.raw.2.1,h.raw.2.2,q.mid,q.low,q.top]
  exact (show ∀ a b c,
    first a true=a ∧ (b ^^ first a true)=(b ^^ a) ∧ last a b c true=(c ^^ a)
    by decide +kernel) _ _ _

theorem Ready.positive (h : Ready x m n) (p : n≠0) :
    frame x 20 (-12)=low (m+3) ∧
    frame x 22 (-16)=mid (m+3) ∧ frame x 21 (-17)=top (m+3) := by
  have q := h.signal
  rw [decide_eq_false p] at q
  have g := jump m
  rw [q.mid,q.top,q.low,←g.1,←g.2.1,←g.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.copy (h : Ready x m (n+24)) :
    let y := frame x 1551360
    y (-12)=frame x 20 (-12) ∧ y (-16)=frame x 22 (-16) ∧ y (-17)=frame x 21 (-17) := by
  obtain ⟨l,d,t⟩ := h.positive (by omega)
  obtain ⟨l',d',t'⟩ := h.step.raw
  exact ⟨l'.trans l.symm,d'.trans d.symm,t'.trans t.symm⟩

theorem Ready.forced (h : Ready x m n) (p : n≠0) :
    let y := flip (frame x 11) 0
    frame y 9 (-12)= !frame x 20 (-12) ∧
    frame y 11 (-16)= !frame x 22 (-16) ∧
    (frame y 10 (-17)≠frame x 21 (-17) ↔ low m=false ∧ mid m=false) := by
  have q := h.signal
  rw [decide_eq_false p] at q
  obtain ⟨a,b,c⟩ := h.forceZero p
  dsimp only
  rw [a,b,c,q.mid,q.top,q.low]
  cases low m <;> cases mid m <;> cases top m <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Seven
