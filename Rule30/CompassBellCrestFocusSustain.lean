import Rule30.CompassBellCrestFocusSeries

/-!
The first positive interval lasts four ordinary ticks. On the fifth
tick both detector cells are one. The claim concerns the first
interval only. Later positive intervals may occur.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {t : Nat}

theorem Pulse.ten (p : Pulse x b) : Has x (b-4) 10 875 := by
  have low : ∀ i : Fin 5,(875:Nat).testBit i.val=ground 11 (4-i.val) := by
    decide +kernel
  have high : ∀ i : Fin 5,(875:Nat).testBit (5+i.val)=(0xadb:Nat).testBit i.val := by
    decide +kernel
  intro i l
  by_cases m : i<5
  · rw [show b-4+↑i=b-↑(4-i:Nat) by omega,p.1]
    exact low ⟨i,m⟩
  have u := high ⟨i-5,by omega⟩
  change (875:Nat).testBit (5+(i-5))=_ at u
  rw [Nat.add_sub_of_le (by omega : 5≤i)] at u
  rw [show b-4+↑i=b+1+↑(i-5:Nat) by omega,←p.2 _ (by omega)]
  exact u

theorem Pulse.four (p : Pulse x b) (r : t≤4) :
    run x t b=decide (t=4) ∧ run x t (b+1)=true := by
  have tab : ∀ i : Fin 5,
      (evolve 875 i.val).testBit (4-i.val)=decide (i.val=4) ∧
      (evolve 875 i.val).testBit (5-i.val)=true := by decide +kernel
  have t1 := p.ten.after (m:=10-2*t) t (by omega)
  have z := tab ⟨t,by omega⟩
  change (evolve 875 t).testBit (4-t)=decide (t=4) ∧ (evolve 875 t).testBit (5-t)=true at z
  rw [t1 _ (by omega),t1 _ (by omega),show b-4+↑t+↑(4-t:Nat)=b by omega,
    show b-4+↑t+↑(5-t:Nat)=b+1 by omega] at z
  exact z

theorem Pulse.interval (p : Pulse x b) (r : t≤4) :
    hit (run x t) b ↔ t<4 := by
  rw [hit,(p.four r).1,(p.four r).2,decide_eq_false_iff_not]
  simp only [eq_self_iff_true,and_true]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series

open Bell.Crest.Scan.Split.Grid.Series (Bank)

theorem sustained {s : CTS.Config model.prog} {x : Row} (p : sim.Rel s x) (m : model.marked s)
    {t : Nat} (l : t≤4) :
    Watched.alarm.fires (run x (11+t)) ↔ t<4 := by
  rcases p with ⟨a,j,e,rfl,rfl⟩
  have h := pulseAt e ((Canal.atZero _).mp ((immediate e).mpr m))
  rw [run_add,Canal.atZero]
  exact h.interval l

theorem duration {a : Bank} (h : a.hit) {t : Nat} (l : t≤4) :
    Watched.alarm.fires (run (code.row a.seed) (13*a.testAt+11+t)) ↔ t<4 := by
  rw [installed,run_add,run_add,Canal.atZero]
  exact (packet h).interval l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
