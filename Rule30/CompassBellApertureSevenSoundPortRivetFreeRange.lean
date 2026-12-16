import Rule30.CompassBellApertureSevenSoundPortRivetFreeSignal

/-!
A standing western witness. At column −4045 the trace differs from
the column 2444 sites farther west on one tick per round. At every
site farther west the traces 2444 apart agree on every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range

def Live (x : Row) := Entry x ∧ ¬heard x

theorem Live.clear (h : Live x) (j : Nat) : launch x j=false :=
  Bool.eq_false_iff.mpr fun e => h.2 ((Free.exact h.1).mpr ⟨j,e⟩)

theorem Live.sync (h : Live x) (j : Nat) (u : Nat) (l : u<26) :
    Aligned (run x (26*j+u)) (wave Loop.high) u := by
  have e := renew h.1 (j:=j) (fun i _ => h.clear i)
  rw [run_add]
  by_cases a : u≤20
  · exact (arriving e a).1
  have q := h.clear j
  rw [launch,input,run_add] at q
  rw [show u=20+(u-20) by omega]
  exact (closing e q (u:=u-20) (by omega)).1

theorem Live.space (h : Live x) (t i : Nat) :
    run x t (-↑i)=(Loop.track i).1.testBit (t%26) := by
  have g := h.sync (t/26) (t%26) (by omega)
  rw [show 26*(t/26)+t%26=t by omega] at g
  rw [g,Loop.phase,Loop.bits,Nat.mod_mod]

theorem cycle (n : Nat) :
    (Loop.track (4046+n+2444)).1=(Loop.track (4046+n)).1 := by
  have e := congrArg Prod.snd (Loop.periodic n)
  rw [show 4047+n+2444=4046+n+2444+1 by omega,
    show 4047+n=4046+n+1 by omega] at e
  exact e

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem seam :
    (Loop.track 4045).1=0x200ae1a ∧ (Loop.track 6489).1=0x2002e1a := by
  decide +kernel

theorem Live.edge (h : Live x) (t : Nat) :
    run x t (-4045) ≠ run x t (-6489) ↔ t%26=15 := by
  have g : ∀ j : Fin 26,
      (0x200ae1a:Nat).testBit j.val ≠ (0x2002e1a:Nat).testBit j.val ↔ j.val=15 := by
    decide +kernel
  rw [show (-4045:Int)= -↑(4045:Nat) by omega,show (-6489:Int)= -↑(6489:Nat) by omega,
    h.space,h.space,seam.1,seam.2]
  exact g ⟨t%26,by omega⟩

theorem Live.deep (h : Live x) (t d : Nat) (u : 0<d) :
    run x t (-4045-↑d)=run x t (-6489-↑d) := by
  rw [show (-4045:Int)-↑d= -↑(4046+(d-1):Nat) by omega,
    show (-6489:Int)-↑d= -↑(4046+(d-1)+2444:Nat) by omega,h.space,h.space,cycle]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range
