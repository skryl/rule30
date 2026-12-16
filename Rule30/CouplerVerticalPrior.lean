import Rule30.CouplerVerticalSensor
import Rule30.CouplerVerticalPulse
import Rule30.QueueVetoGeneratedBase

/-! The early region consists of a blank moving edge and a
translated anchor. The comparison never needs its phase. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Vertical
open QueueVeto.Generated (anchor)

def Prior (x : Row) (T : Nat) :=
  ∃ e d : Int, -1≤d ∧ d≤40 ∧
    (∀ t : Nat, ↑t < e+d-30 → run x t (-30)=false) ∧
    (∀ t : Nat, e≤↑t → t+61<T → run x t (-30)=run anchor (↑t-e).toNat (d-30))

def Match (x : Row) (t : Nat) :=
  ∀ j<116, run x (t+j) (-30)=marker.testBit j

def fires (x : Row) (t : Nat) := 115≤t ∧ Match x (t-115)

variable {x : Row} {t T : Nat}

private theorem anchored (s : Nat) (u : 6≤s) : Locked (run anchor s) 0 (1+s) := by
  obtain ⟨i,rfl⟩ : ∃ i, s=6+i := ⟨s-6,by omega⟩
  clear u
  induction i with
  | zero =>
    obtain ⟨_,y,e,r⟩ := inspected (k:=6) (t:=1) (z:=0) (ok:=sleeps) (by decide +kernel) 0
    rw [anchor,r]
    rw [sleeps,decide_eq_true_eq] at e
    refine ⟨lower 0 (1+6) y,y%2^11,e,?_⟩
    intro i hi
    rw [upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  | succ i ih =>
    rw [←Nat.add_assoc,run,←Nat.add_assoc]
    exact ih.step.2

theorem different (k p : Nat)
    (w : ∀ j<14, ground (p+j) k=code.testBit j) : False := by
  have v := (w 0 (by decide)).symm.trans ((show ground (p+0) k=ground (p+13) k by
    simp [ground,field]).trans (w 13 (by decide)))
  exact (by decide : code.testBit 0≠code.testBit 13) v

theorem past (s : Nat) (q : 6≤s) (d : Int) (lo : -1≤d) (hi : d≤40)
    (w : ∀ j<14, run anchor (s+j) (d-30)=code.testBit j) : False := by
  by_cases a : d≤30
  · have v : ∃ i : Nat, i≤31 ∧ d-30=0-↑i := ⟨(30-d).toNat,by omega,by omega⟩
    obtain ⟨i,_,r⟩ := v
    refine different i (1+s) fun j z => ?_
    rw [Nat.add_assoc,←(anchored (s+j) (by omega)).1 i,←r,w j z]
  obtain ⟨i,b,r⟩ : ∃ i : Nat, i<10 ∧ d-30=0+1+↑i := ⟨(d-31).toNat,by omega,by omega⟩
  exact excluded (anchored s q) b (fun j z => by rw [←r,←run_add,w _ z])

theorem Match.header (m : Match x t) (j : Nat) (h : j<14) :
    run x (t+39+j) (-30)=code.testBit j := by
  have r : ∀ i : Fin 14, marker.testBit (39+i.val)=code.testBit i.val := by decide +kernel
  rw [Nat.add_assoc,m _ (by omega)]
  exact r ⟨j,h⟩

theorem Prior.recent (h : Prior x T) (m : Match x t) : T≤t+113 := by
  obtain ⟨e,d,a,b,g,l⟩ := h
  have r : e+d-30≤↑t := by
    apply Int.le_of_not_gt
    intro u
    exact (by decide : marker.testBit 0≠false) ((m 0 (by decide)).symm.trans (g t u))
  apply Nat.le_of_not_lt
  intro u
  apply past (↑(t+39:Nat)-e).toNat (by omega) d a b
  intro j k
  have c := m.header j k
  rw [l _ (by omega) (by omega),
    show (↑(t+39+j:Nat)-e).toNat=(↑(t+39:Nat)-e).toNat+j by omega] at c
  exact c

end Vertical
end Rule30.Coupler
