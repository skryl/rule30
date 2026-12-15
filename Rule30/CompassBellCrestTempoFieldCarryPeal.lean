import Rule30.CompassBellCrestTempoFieldCarryChimeBell
import Rule30.ForwardTrace

/-! The two operand primers have an exact rightmost discrepancy.
It is visible before any schedule or generated state is known. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur
open Rule30.HiddenTile.Oak (station)

open Rule30.HiddenTile.Pine (Below put)
open Rule30.HiddenTile.Pine.Stream (putSame)
open Routing.Op (LeftEq Pins)

variable {x y : Row} {j p : Int} {a b : Bool} {n : Nat}

theorem inverse (h : Rightmost x y p) (l : p<j-1) (d : Bool) :
    Rightmost (put j d x) (put j d y) (p-1) := by
  have g (i : Int) (q : p-1<i) : put j d x i=put j d y i :=
    putSame (fun k lo _ => h.2 _ (by omega))
  refine ⟨?_,g⟩
  intro f
  have u : Below (put j d x) j (put j d x) := fun _ _ => rfl
  have v : Below (put j d y) j (put j d y) := fun _ _ => rfl
  apply h.1
  rw [←u.restore _ l,←v.restore _ l,Rule30.step,Rule30.step,f,
    g _ (by omega),g _ (by omega)]

theorem transport (h : Rightmost x y p) (l : p<j-↑n)
    (u : ∀i<n,(primer a).testBit i=(primer b).testBit i) :
    Rightmost (push j a n x) (push j b n y) (p-↑n) := by
  induction n generalizing p x y with
  | zero => rw [push,push,Int.natCast_zero,Int.sub_zero];exact h
  | succ n ih =>
    rw [push,push,u _ (by omega),show p-↑(n+1)=p-1-↑n by omega]
    exact ih (inverse h (by omega) _) (by omega) (fun i g => u i (by omega))

theorem truncate (j : Int) (b : Bool) (x : Row) (n r : Nat) :
    ∃y,push j b (n+r) x=push j b n y := by
  induction r generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ r ih =>
    rw [←Nat.add_assoc,push]
    exact ih _

set_option maxHeartbeats 600000 in
theorem common : ∀i : Fin 760,(primer false).testBit i.val=(primer true).testBit i.val := by
  decide +kernel


theorem fork (j : Int) (a b : Bool) (x y : Row) (n : Nat)
    (g : ∀i<n,(primer a).testBit i=(primer b).testBit i)
    (d : (primer a).testBit n≠(primer b).testBit n) :
    Rightmost (push j a (n+1) x) (push j b (n+1) y) (j-↑n-2-↑n) := by
  rw [push.eq_2 j a x n,push.eq_2 j b y n]
  refine transport (j:=j) (n:=n) (p:=j-↑n-2) ?_ (by omega) g
  constructor
  · rw [put,put,if_neg (by omega),if_neg (by omega),Int.sub_self,Int.toNat_zero]
    revert d
    generalize (primer a).testBit n=s
    generalize (primer b).testBit n=t
    cases s <;> cases t <;> decide
  intro i l
  rw [put,put,if_neg (by omega),if_neg (by omega)]
  have z : 0<(i-(j-↑(n:Nat)-2)).toNat := by omega
  generalize (i-(j-↑(n:Nat)-2)).toNat=r at z ⊢
  cases r with
  | zero => omega
  | succ r =>
    cases (primer a).testBit n <;> cases (primer b).testBit n <;>
      simp [Nat.testBit_succ]


theorem divergence (h : a≠b) (j : Int) (x y : Row) :
    Rightmost (push j a 1100 x) (push j b 1100 y) (j-1522) := by
  obtain ⟨u,e⟩ := truncate j a x 761 339
  obtain ⟨v,f⟩ := truncate j b y 761 339
  have g : ∀i<760,(primer a).testBit i=(primer b).testBit i := by
    intro i hi
    cases a <;> cases b
    · rfl
    · exact common ⟨i,hi⟩
    · exact (common ⟨i,hi⟩).symm
    rfl

  have d : (primer a).testBit 760≠(primer b).testBit 760 := by
    exact (show ∀s t,s≠t → (primer s).testBit 760≠(primer t).testBit 760 by decide +kernel) a b h
  rw [show (1100:Nat)=761+339 by rfl,e,f,
    show j-1522=j-↑(760:Nat)-2-↑(760:Nat) by omega]
  exact fork j a b u v 760 g d

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
