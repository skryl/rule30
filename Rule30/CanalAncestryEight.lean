import Rule30.CanalAncestryEightCheck
import Rule30.CanalAncestryAlarm

/-! The sample at site b+5 in phase three is an exact eight-tick
warning of first contact after an arbitrary quiet past of length ≥32. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
open Packet Plan.Packed

def incoming (v : Nat) := (evolve (join 1 8 0x5d v) 8).testBit 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem casesTable : ∀ i : Fin 512,
    incoming i.val≠i.val.testBit 4 → index i.val<size ∧
      (proof.item (index i.val)).covers 3 32 9 i.val=true := by decide +kernel

private theorem read (x : Row) (j : Int) (n : Nat) :
    ∃ v<2^n,Has x j n v := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨v,_,h⟩ := ih (j+1)
    refine ⟨prepend (x j) v % 2^(n+1),Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    cases i with
    | zero => rw [low,Int.natCast_zero,Int.add_zero]
    | succ i =>
      rw [high,h _ (by omega)]
      congr 1
      omega

variable {x : Row} {b : Int} {t p v : Nat}

theorem east (l : Lower x b 3) (w : Has x (b+1) 9 v) :
    run x 8 (b+1)=incoming v := by
  have a : ∀ i : Fin 8,(0x5d:Nat).testBit i.val = ground 3 (7-i.val) := by decide +kernel
  have h : Has x (b-7) 8 0x5d := by
    intro i hi
    rw [show b-7+↑i=b-↑(7-i:Nat) by omega,l]
    exact a ⟨i,hi⟩
  rw [show b+1=b-7+↑(8:Nat) by omega] at w
  have e := (h.append w).after (m:=1) 8 (by decide) 0 (by decide)
  rw [show b-7+↑(8:Nat)+↑(0:Nat)=b+1 by omega] at e
  exact e.symm

theorem warning (l : Lower x b p) (q : Quiet x b t) (k : 32≤t) (r : (p+t)%13=3) :
    run x (t+8) (b+1)=run x t (b+5) := by
  obtain ⟨v,d,w⟩ := read (run x t) (b+1) 9
  have c := (wall l q).phase (u:=3) r
  rw [run_add,east c w,show b+5=b+1+↑(4:Nat) by omega,←w _ (by decide)]
  apply Classical.byContradiction
  intro h
  obtain ⟨i,u⟩ := casesTable ⟨v,d⟩ h
  have a := Chart.sound checked i
  exact Block.reject a l q k w (by rw [r]; exact u)

theorem exact (l : Lower x b p) (q : Quiet x b t) (k : 32≤t) (r : (p+t)%13=3) :
    First x b (t+8) ↔ run x t (b+5)=true := by
  have u : ∀ i,t≤i → i≤t+8 → Quiet x b i := by
    intro i hi
    induction hi with
    | refl => intro _; exact q
    | step h ih =>
      rename_i i
      intro h' m e v
      have lower_bound : t≤i := h
      have upper_bound : i+1≤t+8 := h'
      have a := ih (by omega)
      by_cases c : m<i
      · exact a m c v
      rw [show m=i by omega] at v
      have g := (synchronizes (t:=i) l ⟨v,a⟩ (by omega)).1
      omega
  have s := u (t+8) (by omega) (by omega)
  have g := (wall l s).phase (u:=11) (by omega)
  rw [First,hit,g.current,warning l q k r]
  exact ⟨fun h => h.1.2,fun h => ⟨⟨by decide,h⟩,s⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
