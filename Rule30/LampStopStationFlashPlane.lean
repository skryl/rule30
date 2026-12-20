import Rule30.LampStopStationFlash
import Rule30.LampStopStationInstantGate

/-!
The Cadence Plane queue can signal that it is empty on the same
row where the last deletion is visible, without sampling on a
schedule. The head intervention silences this local signal for
all time, and restoring the single latch bit brings it back.
-/
namespace Rule30.LampStop.Station.Flash
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Cadence
open Quick.Stop.Free.Port.Map.Ten (Break)
open Instant (observe rescue)
set_option Elab.async false
set_option maxRecDepth 1200
set_option maxHeartbeats 3000000

variable {x y : Row} {k t : Nat} {a b c d : Bool}

theorem dark (h : Primed x) (p : cyclic x) (t : Nat) : ¬light (run x t) :=
  quiet h (k:=t+1) (fun j _ => Bool.eq_false_iff.mpr
    (fun q => h.exact.2.1.mpr ⟨j,q⟩ p)) (by omega)

theorem output (q : Output x y) : light y ↔ y 22=false :=
  ⟨fun g => g.2.2,fun b => ⟨(q.frame 23 (by decide)).symm,(q.frame 29 (by decide)).symm,b⟩⟩

theorem coincidence (h : Primed x) (e : eligible x k) (l : 3≤k) :
    light (run x (11*k+3)) ↔ A x k=true ∧ C x k=true := by
  rw [output (actual h e l).out]
  change G x k=false ↔ _
  rw [(ordinary h e l).2.2.2,nand,Bool.not_eq_false',Bool.and_eq_true]

private theorem waiting (a b c d : Bool) : eligible (Plane.board a b c d) 8 :=
  (Plane.load a b c d).clock (fourth true b true d)

theorem plane (a b c d : Bool) (t : Nat) :
    let x := Plane.board a b c d
    (first x t ↔ b=false ∧ d=false ∧ t=91) ∧
    (Watch.first x t ↔ b=false ∧ d=false ∧ t=91) := by
  have h := (Plane.load a b c d).warm
  have e := waiting a b c d
  have l : eligible (Plane.board a b c d) 4 := fun i m => e i (by omega)
  dsimp only
  rw [together h l,Watch.report h l,(Plane.exact a b c d).2]
  rw [show t+29=120 ↔ t=91 by omega];exact ⟨Iff.rfl,Iff.rfl⟩

/-- No external contact time is required to stop the run. -/
theorem halts (a b c d : Bool) :
    Halts CTS.next CTS.halted (Cadence.start [a,b,c,d]) ↔
      ∃ t,light (run (Plane.board a b c d) t) := by
  rw [(Plane.exact a b c d).1]
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨b0,d0,_⟩ := ((Plane.exact a b c d).2 _).mp p
    exact ⟨91,((plane a b c d 91).1.mpr ⟨b0,d0,rfl⟩).1⟩
  rintro ⟨t,p⟩
  by_cases u : b=true ∨ d=true
  · have r := (Plane.forever a b c d u).1
    exact False.elim (dark (Plane.load a b c d).warm
      (fun i => by rw [r,r,period]) t p)
  exact ⟨120,((Plane.exact a b c d).2 _).mpr ⟨Bool.eq_false_iff.mpr
    (fun m => u (Or.inl m)),Bool.eq_false_iff.mpr (fun m => u (Or.inr m)),rfl⟩⟩

/-- Connect the direct stop to the FIFO at the first fully generated
contact. Read the alarm from just three cells, independent of the tape
decoder. Before tick 91 the alarm never matches, even between commands. -/
theorem stored (a b c d : Bool) :
    let x := Plane.board a b c d
    (∀ t<91,¬light (run x t)) ∧
    (light (run x 91) ↔ (observe (run x 91)).tape=[]) := by
  have e := waiting a b c d
  have h := (Plane.load a b c d).warm
  have r := Instant.stored a b c d
  dsimp only at r ⊢
  constructor
  · intro t l
    by_cases m : t<88
    · exact quiet h e m
    have a0 := h.visit e
    have q : delay (run (Plane.board a b c d) (11*8))=0 ∨
        delay (run (Plane.board a b c d) (11*8))=2 := by
      rcases Map.Wave.classify h e (by decide) with v|v
      · exact Or.inl v.2
      exact Or.inr v.2.1
    have p := trial (t:=t-88) a0 q (by omega) (Or.inr (by omega))
    rw [←run_add,show 11*8+(t-88)=t by omega] at p
    exact fun f => by have := (p.mp f).2;omega
  rw [output (actual h e (by decide)).out,r.1]
  have eq (y : Row) : (observe y).x22=y 22 := rfl
  have u := r.2.2.1
  rw [eq] at u
  rw [u]
  cases b <;> cases d <;> decide

private theorem restarted (a c : Bool) : Primed (Plane.orbit a c 33) := by
  have p : Primed (seedRow (Plane.first a c)) :=
    Port.init (by cases a <;> cases c <;> decide +kernel)
  rw [Plane.orbit,if_neg (by decide),Plane.atThirty,show 33-30=3 by decide,
    Independent.restore p]
  exact Port.init (by cases a <;> cases c <;> decide +kernel)

private theorem future (a c : Bool) (t : Nat) :
    run (Plane.orbit a c 33) t=Plane.orbit a c (33+t) := by
  rw [Plane.orbit,if_neg (by decide),Plane.orbit,if_neg (by omega),
    ←run_add,show 33-30+t=33+t-30 by omega]

/-- The write changes the latch outcome, with no spurious stop in
the fourteen-tick gap after the intervention. -/
theorem inhibited (a c : Bool) (t : Nat) : ¬light (Plane.orbit a c t) := by
  by_cases w : t<33
  · have m (i : Int) (u : i≤22) :
        Plane.orbit a c t i=run (Plane.original a c) t i := by
      rw [Plane.orbit]
      split
      · rfl
      conv => rhs;rw [show t=30+(t-30) by omega,run_add]
      apply light_cone
      intro j _ _
      rw [Plane.altered,Triplet.flip,if_neg (by omega)]
    rw [light,m _ (by decide),m _ (by decide),m _ (by decide)]
    exact (stored a false c false).1 _ (by omega)
  have u : cyclic (Plane.orbit a c 33) := by
    intro i
    rw [future,future,Plane.clock,Plane.clock,←Nat.add_assoc,period]
  rw [show t=33+(t-33) by omega,←future]
  exact dark (restarted a c) u _

theorem restored (a c : Bool) :
    (∀ t<91,¬light (rescue a c t)) ∧ light (rescue a c 91) ∧ Break (rescue a c) 120 := by
  have h := Plane.rejoin a c
  have l : eligible (Plane.after a c) 4 := h.clock (k:=2) (fun i _ q => Plane.ongoing ⟨i,q⟩)
  have q := (changed h.warm l (by decide) false).out
  refine ⟨fun t m => by rw [rescue,if_pos m];exact inhibited a c t,?_,Instant.rescued a c⟩
  rw [rescue,if_neg (by decide),Nat.sub_self,run,
    show Plane.orbit a c 91=run (Plane.after a c) (11*4+3) by
      rw [Plane.orbit,if_neg (by decide),Plane.after,←run_add]]
  exact (output q).mpr rfl

end Rule30.LampStop.Station.Flash
