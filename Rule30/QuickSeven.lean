import Rule30.QuickActivity
import Rule30.FrontGuard

/-!
A stationary seven-tick background for the 01 detector.
The first six high clock ticks agree with the eight-tick processor.
The low tick tests its sum. The spatial period is fifteen cells.
-/
namespace Rule30.Quick.Seven

def tile : Nat → Nat
  | 0 => 0x2887 | 1 => 0x2dc9 | 2 => 0x247f | 3 => 0x3e81
  | 4 => 0x02c3 | 5 => 0x4665 | _ => 0x6bbc

def base (t : Nat) : Row := fun i => (tile (t%7)).testBit (i%15).toNat

theorem shift (t : Nat) (j i : Int) (hj : j%15=0) : base t (j+i)=base t i := by
  rw [base,base,show (j+i)%15=i%15 by omega]

theorem phase (t : Nat) : base (t+7)=base t := by
  funext i
  rw [base,base,show (t+7)%7=t%7 by omega]

theorem evolve (t : Nat) : step (base t)=base (t+1) := by
  have u : ∀ d : Fin 7, ∀ k : Fin 15, localRule
      ((tile d.val).testBit ((k.val+14)%15)) ((tile d.val).testBit k.val)
      ((tile d.val).testBit ((k.val+1)%15))=
      (tile ((d.val+1)%7)).testBit k.val := by decide +kernel
  funext i
  have a := u ⟨t%7,by omega⟩ ⟨(i%15).toNat,by omega⟩
  rw [show ((i%15).toNat+14)%15=((i-1)%15).toNat by omega,
    show ((i%15).toNat+1)%15=((i+1)%15).toNat by omega,
    show (t%7+1)%7=(t+1)%7 by omega] at a
  exact a

theorem advance (t : Nat) : run (base 0) t=base t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,evolve]

theorem zero (t : Nat) : base t 0=decide (t%7≠6) := by
  have h : ∀ d : Fin 7, (tile d.val).testBit 0=decide (d.val≠6) := by decide
  exact h ⟨t%7,by omega⟩

theorem quiet (t : Nat) : ¬Watched.alarm.fires (base t) := by
  rw [Watched.alarm_iff]
  exact (show ∀ d : Fin 7, ¬ ((tile d.val).testBit 0=false ∧
    (tile d.val).testBit 1=true) by decide) ⟨t%7,by omega⟩

def First (x : Row) (d : Nat) :=
  Watched.alarm.fires (run x d) ∧ ∀ t<d, ¬Watched.alarm.fires (run x t)

theorem First.extend {x : Row} {d k : Nat}
    (a : First (run x k) d) (b : ∀ t<k, ¬Watched.alarm.fires (run x t)) :
    First x (k+d) := by
  refine ⟨by rw [run_add]; exact a.1,?_⟩
  intro t ht
  by_cases lo : t<k
  · exact b _ lo
  rw [show t=k+(t-k) by omega,run_add]
  exact a.2 _ (by omega)

end Rule30.Quick.Seven
