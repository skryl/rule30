import Rule30.CompassBellApertureSevenSoundPortRivetReef

/-! Every quiet contact becomes a permitted low command. The
same row supplies the next contact ten ticks after that command.
Every renewed contact has a single-site veto if active. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef
open Meter.Thirteen

variable {x : Row}

theorem low (h : Ready x) (q : read x=false) : Has x (-2) 7 68 := by
  obtain ⟨p,r,s⟩ := h.survivor q
  intro i l
  match i with
  | 0 => exact (h.lower 2).symm
  | 1 => exact (h.lower 1).symm
  | 2 => exact h.lower.current.symm
  | 3 => exact h.front.symm
  | 4 => exact p.symm
  | 5 => exact r.symm
  | 6 => exact s.symm
  | _+7 => omega

theorem Ready.admit (h : Ready x) : Admitted (run x 3) := by
  refine ⟨(reach h.lower h.front).2,?_⟩
  by_cases u : read x=true
  · exact .inl (h.output.trans u)
  have r := low h (Bool.eq_false_iff.mpr u)
  let z := Plan.Packed.pack (fun i=>x (5+↑i)) 4
  have p : Has x (-2+↑(7:Nat)) 4 z := by
    intro i l
    rw [Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and]
    rfl
  have g := ((r.append p).after (m:=5) 3 (by decide))
  have a : ∀v : Fin 16,evolve (Plan.Packed.join 1 7 68 v.val) 3%2^5∈[14,22,30] := by
    decide +kernel
  refine .inr ⟨_,a ⟨z,Plan.Packed.pack_lt _ _⟩,?_⟩
  intro i l
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact g i l

theorem renewed (h : Admitted x) (q : x 1=false) : Fresh (run x 10) := by
  have nav (i : Nat) (l : i≤10) :
      Lower (run x i) 0 (11+i) ∧ (sector 0 i).holds (run x i) 0 := by
    induction i with
    | zero => exact ⟨h.1,h.low q⟩
    | succ i ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      exact (Canal.Stage.advance u v (safeLap ⟨i,by omega⟩)).2
  obtain ⟨a,v,g,r⟩ := nav 10 (by decide)
  have tab : ∀j∈(sector 0 10).free,let z:=(sector 0 10).val j
      z.testBit 0=false ∧ (z.testBit 2=true → z.testBit 1=true) ∧
      (z.testBit 1=true → z.testBit 2=true ∨ z.testBit 3=true) := by
    decide +kernel
  have m := tab v g
  dsimp only at m
  rw [r 0 (by decide),r 1 (by decide),r 2 (by decide),r 3 (by decide)] at m
  exact ⟨⟨a.phase (by decide),m.1,m.2.1⟩,m.2.2⟩

theorem Ready.next (h : Ready x) (q : read x=false) :
    trace x 0 8 13 ∧ Fresh (run x 13) := by
  have u := h.output.trans q
  have g := (h.admit.next u).1
  have d := renewed h.admit u
  rw [←run_add] at d
  refine ⟨⟨?_,d.lower.phase (by decide)⟩,d⟩
  intro i l
  by_cases m : i<3
  · exact (reach h.lower h.front).1 i m
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=3+k := ⟨i-3,by omega⟩
  rw [run_add,←Nat.add_assoc]
  exact g.1 k (by omega)

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
