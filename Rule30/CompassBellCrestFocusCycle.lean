import Rule30.CompassBellCrestFocusTrace

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
open Packet Plan.Packed

variable {x : Row} {b : Int} {j t : Nat}

theorem guard (p : ∀ i≤9,x i=base i) : Start x 0 ∧ Guard x 0 0 := by
  refine ⟨start (fun i l => p _ (by omega)),(9,156),by decide,?_⟩
  have table9 : ∀ i : Fin 9,(156:Nat).testBit i.val=base (0+1+↑i.val) := by decide +kernel
  intro i l
  rw [p _ (by omega)]
  exact table9 ⟨_,l⟩

theorem Guard.reset (g : Guard x b 0) (h : Start x b) (q : Quiet x b (13*j)) :
    Guard (run x (13*j)) b 0 := by
  have e := g.later h q
  rwa [Guard,show 13*j%13=0 by omega] at e

theorem Guard.cycle (g : Guard x b 0) (h : Start x b)
    (s : hit (run x 11) b → Pulse (run x 11) b) (r : t<13) :
    observe (run x t) b t=branch x b := by
  by_cases l : t≤11
  · exact g.carries h s l
  rw [show t=12 by omega]
  change (!run x 12 (b+2))=_
  by_cases e : hit (run x 11) b
  · have p := s e
    rw [g.readPulse h p]
    have f := p.2.after (m:=1) 1 (by decide) 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,show b+1+↑(1:Nat)=b+2 by omega] at f
    change (!run (run x 11) 1 (b+2))=true
    rw [←f]
    decide +kernel
  have w : Quiet x b 12 := by
    intro i a
    rcases (show i<11 ∨ i=11 by omega) with q|rfl
    · exact h.extend (j:=0) (fun _ u => by omega) (t:=11) (by decide) _ q
    exact e
  rw [Bool.eq_false_iff.mpr (mt (g.fire h) e)]
  obtain ⟨v,z⟩ := stateAt h w
  change (!(read (run x 12) b).2.1)=false
  rw [z.2.2]
  exact (by decide +kernel : ∀ w∈table 12,(!(bits w.1).2.1)=false) _ z.2.1

theorem Guard.immediate (g : Guard x b 0) (h : Start x b)
    (s : hit (run x 11) b → Pulse (run x 11) b) :
    hit (run x 11) b ↔ branch x b=true :=
  ⟨fun a => g.readPulse h (s a),g.fire h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
