import Rule30.QuickLibrarySteerPicketVaultRanks
import Rule30.QuickLibrarySteerPicketVaultSound

namespace Rule30.Quick.Seven.Library.Steer.Picket.Vault
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Every visit before a first low either preserves the ten-site
stock or consumes a unit of a budget of at most 133. -/

open Classical

def budget (x : Row) := rank r0 x 0
noncomputable def toll (x : Row) := if Prefix x 10 then 0 else 1
noncomputable def bill (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => toll x + bill (run x 4) n

variable {x : Row} {n : Nat}

private theorem lowThree : ∀z : Fin 1024,z.val.testBit 0=true →
    z.val.testBit 1=false → (z.val.testBit 2=true ↔ z.val%8=5) := by
  decide +kernel

theorem classify (h : Head x) :
    if x 2 then budget x≤267 ∧ budget x≠1 ∧
      (Prefix x 10 ∨ budget x=0 ∨ budget x%2=1)
    else budget x=1 := by
  let z := pack (fun i => x (0+↑i)) 10
  have l : z<1024 := pack_lt _ 10
  have a : Has x 0 10 z := fun i e => by simp [z,pack_bit,e]
  have r : x 2=true ↔ z%8=5 := by
    have e := lowThree ⟨z,l⟩ ((a 0 (by decide)).trans (h 0 (by decide)))
      ((a 1 (by decide)).trans (h 1 (by decide)))
    change z.testBit 2=true ↔ z%8=5 at e
    rw [a 2 (by decide)] at e
    exact e
  have m : Mark z (budget x) := by
    unfold budget
    rw [walk _ _ _ a]
    exact marked (start ⟨z,l⟩) _ _
  rw [Mark] at m
  split
  · rename_i y
    have q := r.mp y
    rw [if_pos q] at m
    refine ⟨m.1,m.2.1,m.2.2.imp_left ?_⟩
    intro e i p
    by_cases u : i<0
    · exact h i (by omega)
    rw [e] at a
    have d : ∀k : Fin 10,(0x2fd:Nat).testBit k.val=stock (0+↑k.val) := by decide +kernel
    have b := (a i.toNat (by omega)).symm.trans (d ⟨i.toNat,by omega⟩)
    simpa only [show (0:Int)+↑i.toNat=i by omega] using b
  · rename_i y
    have q := mt r.mpr y
    rw [if_neg q] at m
    exact m

theorem spend (h : Head x) (q : x 2=true) :
    budget (run x 4)+budget x%2≤budget x := by
  have a := classify h
  rw [if_pos q] at a
  have e : Prefix x 3 := by
    intro i l
    by_cases y : i=2
    · subst i;exact q
    exact h _ (by omega)
  have s := step x (h (-1) (by decide)) step0 (fun _ => a.2.1)
  have t := step (run x 1) (e.cone 1 (-1) (by decide)) step1 (by intro e;contradiction)
  have u := step (run x 2) (e.cone 2 (-1) (by decide)) step2 (by intro e;contradiction)
  have v := step (run x 3) (e.cone 3 (-1) (by decide)) step3 (by intro e;contradiction)
  change budget (run x 4) < rank r3 (run x 3) 0+1-0 at v
  change rank r3 (run x 3) 0 < rank r2 (run x 2) 0+1-0 at u
  change rank r2 (run x 2) 0 < rank r1 (run x 1) 0+1-0 at t
  change rank r1 (run x 1) 0 < budget x+1-budget x%2 at s
  omega

theorem rest (a : trip x (n+1)) : trip (run x 4) n := by
  constructor
  · intro k l
    rw [←run_add,show 4+4*k=4*(k+1) by omega]
    exact a.1 _ (by omega)
  rw [←run_add,show 4+4*n=4*(n+1) by omega]
  exact a.2

theorem charge (h : Head x) (a : trip x n) : 2*bill x n+1≤budget x := by
  induction n generalizing x with
  | zero =>
    have u := classify h
    have q : x 2=false := a.2
    rw [q,if_neg (by decide)] at u
    rw [bill,u]
    decide
  | succ n ih =>
    have q : x 2=true := a.1 0 (by omega)
    have v := ih (h.next q) (rest a)
    have d := spend h q
    have c := classify h
    rw [if_pos q] at c
    rw [bill,toll]
    split
    · omega
    rename_i g
    have e := c.2.2.resolve_left g
    omega

theorem limit (h : Head x) (a : trip x n) : bill x n≤133 := by
  have u := classify h
  have d := charge h a
  split at u <;> omega

end Rule30.Quick.Seven.Library.Steer.Picket.Vault
