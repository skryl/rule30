import Rule30.DoubleRelayRead

/-!
A two-counter program in which the physical joint gate controls the
next reported register and is tested again there. The invariant covers
two signed histories with unbounded launch values. The histories merge
in source space after the second conditional debit.
-/
namespace Rule30.Double.Relay
open Rotor.Front.Pair.Compass Ruler

/-- Station enable and the two physical debit levels. -/
def enabled (x : Row) := marked x && !x 9
def spendB (x : Row) (j : Int) := frame x 63 (j+2) || frame x 63 (j+3)
def spendC (x : Row) (j : Int) := if enabled x then run x 1 9 else x (j+1)
def parityC (x : Row) (j : Int) (a : Fin 16) :=
  if enabled x then x 18 else frame x (Mask.delay unmasked a) j

variable (a : Bool) (i : Int)

theorem select : enabled (row a i)=true ↔ (state a i).b=0 := by
  by_cases h : (state a i).tag=0
  · have m : marked (row a i)≠true := fun e =>
      (report a i).2.mp ((marked.iff _).mp e) h
    simp [enabled,m,(State.tag_eq_zero _ |>.mp h).1]
  obtain ⟨e,g⟩ := (report a i).enabled h
  rw [enabled,← State.tag_b,← g,(marked.iff _).mpr e]
  cases u : row a i 9 <;> cases v : row a i 10 <;> simp [flags,u,v]

theorem gate_debit : spendC (row a i) (position i)=debit (state a i) := by
  simp only [spendC,debit,select]
  split
  · rename_i hb
    exact (station a i (by rw [active] at hb;omega)).gate hb
  have r := (Mask.command unmasked (upper (state a i)) (controller a i)).1
  rw [r,upper];split <;> rfl

theorem parities : row a i (position i+1)=(state a i).p ∧
    parityC (row a i) (position i) (state a i).a=(state a i).q := by
  obtain ⟨b,c,_⟩ := Mask.command unmasked (upper (state a i)) (controller a i)
  constructor
  · rw [b,upper];split <;> rfl
  simp only [parityC,select]
  split
  · rename_i hb
    exact (station a i (by rw [active] at hb;omega)).parity
  rename_i hb
  rwa [upper,if_neg hb] at c

/-- The B decrement uses an OR at the moving controller. During both
station commands the C decrement uses site 9 one tick into the command. -/
theorem physical :
    run (row a i) 64=row a (i+1) ∧
    (state a (i+1)).a=State.down (state a i).a ∧
    (state a (i+1)).b=(state a i).b-(spendB (row a i) (position i)).toNat ∧
    (state a (i+1)).c=(state a i).c-(spendC (row a i) (position i)).toNat := by
  have e := (Mask.command unmasked (upper (state a i)) (controller a i)).2.2.2.1
  rw [show (upper (state a i)).a=(state a i).a by rw [upper];split <;> rfl] at e
  rw [advance_state,spendB,e,gate_debit]
  refine ⟨step_row a i,rfl,?_,rfl⟩
  by_cases h : (state a i).a=0 <;> simp [command,State.next,h]

/-- Compare the two independently prescribed outputs of the joint
gate. All three signed amounts use identical fixed-site decoding,
including negative results and the two different ways to debit once. -/
theorem intervention (r s : Bool) :
    let x := launch a
    let y := turn x r
    let z := turn y s
    amount x=2*(a.toNat:Int) ∧ amount y=amount x-r.toNat ∧
    run y 1 9=decide (amount y≠0) ∧ amount z=amount y-s.toNat ∧
    z=seed (last a r s) := by
  obtain ⟨h,g,k⟩ := measure (ready a) r s
  dsimp only
  rw [h.exact,g.exact,k.exact]
  exact ⟨rfl,rfl,g.gate rfl,rfl,terminal _ _ _⟩

/-- If the first level alone is replaced, the next level is produced
by unmodified Rule 30 from the resulting C register. -/
theorem reuse (r : Bool) :
    let y := turn (launch a) r
    amount (run y 64)=amount y-(decide (amount y≠0)).toNat := by
  let y := turn (launch a) r
  obtain ⟨_,_,g,h,_⟩ := intervention a r (run y 1 9)
  change amount (run y 64)=amount y-(decide (amount y≠0)).toNat
  rw [← ordinary y]
  exact h.trans (by rw [show run y 1 9=decide (amount y≠0) from g])

theorem joint (z : Int) :
    both.fires (atTick a z) ↔ a=false ∧ (z=0 ∨ z=64) := by
  rw [both.signal,(track a z).1,value]
  split
  · rename_i aligned
    rw [State.tag_three]
    by_cases b : (state a (z/64)).b=0
    · rcases (active a _).mp b with e|e
      · rw [show z=0 by omega]
        cases a <;> decide
      rw [show z=64 by omega]
      cases a <;> decide
    rw [active] at b
    rw [active]
    omega
  omega

theorem joint_now : both.fires (row a i) ↔ done (state a i) := by
  rw [both.signal,(report a i).1,State.tag_three]
  rfl

def simulation : Simulation command done both where
  Rel s x := ∃ a i, s=state a i ∧ x=row a i
  finish := by
    rintro _ _ ⟨a,i,rfl,rfl⟩ h
    exact ⟨0,(joint_now a i).mpr h⟩
  advance := by
    rintro _ _ ⟨a,i,rfl,rfl⟩ h
    refine ⟨64,by decide,⟨a,i+1,(advance_state a i).symm,step_row a i⟩,?_⟩
    intro j hj u
    rw [row,after,joint] at u
    apply h
    rw [← joint_now,row,joint]
    exact ⟨u.1,by omega⟩

theorem halts : Halts command done (state a i) ↔ both.eventually (row a i) :=
  simulation.correct ⟨a,i,rfl,rfl⟩

/-- A phase-zero input family of unbounded size. The two possible
detector times are consecutive commands. -/
theorem times (n t : Nat) :
    both.fires (run (row a (-32*n)) t) ↔
      a=false ∧ (t=2048*n ∨ t=2048*n+64) := by
  rw [row,after,joint]; exact and_congr_right (fun _ => by omega)

end Rule30.Double.Relay
