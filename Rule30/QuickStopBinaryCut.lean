import Rule30.QuickStopBinaryTrial

/-! Separate single-cell interventions. The two writers and
their children can each suppress the oscillator break. A more
distant head can already be outside the causal cone. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open Port.Queue (Denied denied Stable local_eq)
open Flare.Retry.Anchor (Duet.edit)

set_option maxRecDepth 11000
set_option maxHeartbeats 12000000

theorem first_denied : Denied (start early) 21 109 ∧ Denied (start early) 157 243 := by
  constructor
  · refine denied (k:=2) (n:=40) (r:=8) (ready _) (east _ _)
      (fun j h => (positive early rfl).1.2 j (Nat.lt_trans h (by decide)))
      (by decide) (by decide) ?_
    decide +kernel
  refine denied (k:=15) (n:=102) (r:=8) (ready _) (east _ _)
    (fun j h => (positive early rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

theorem second_denied : Denied (start later) 3 94 ∧ Denied (start later) 169 255 := by
  constructor
  · refine denied (k:=1) (n:=37) (r:=10) (ready _) (east _ _)
      (fun j h => (positive later rfl).1.2 j (Nat.lt_trans h (by decide)))
      (by decide) (by decide) ?_
    decide +kernel
  refine denied (k:=16) (n:=77) (r:=22) (ready _) (east _ _)
    (fun j h => (positive later rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

theorem direct_denied : Denied (start direct) 45 131 := by
  refine denied (k:=5) (n:=40) (r:=18) (ready _) (east _ _)
    (fun j h => (positive direct rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

def Survives (s : Tape) (d p : Nat) :=
  (∀ t≤date s,∀ i≤(4:Int),
    Flare.Retry.Anchor.Duet.edit (start s) d ↑p t i=run (start s) t i) ∧
  alarm.fires (Flare.Retry.Anchor.Duet.edit (start s) d ↑p (date s))

private theorem survives {s : Tape} {d p : Nat}
    (h : hot s=true) (v : 0<p) (l : 4+date s<p+d) : Survives s d p := by
  have f (t : Nat) (b : t≤date s) (i : Int) (e : i≤4) :
      Flare.Retry.Anchor.Duet.edit (start s) d ↑p t i=run (start s) t i := by
    rw [Flare.Retry.Anchor.Duet.edit]
    split
    · rfl
    rw [show (p:Int)=1+↑(p-1:Nat) by omega]
    exact local_eq (i:=p-1) (start s) (d:=d) (by omega) (by omega)
  refine ⟨f,?_⟩
  intro j
  have a : alarm.start+↑j.val≤4 := by
    have b := j.isLt
    change j.val<5 at b
    change (0:Int)+↑j.val≤4
    omega
  rw [f _ (Nat.le_refl _) _ a]
  exact (exact s (date s)).mpr ⟨h,rfl⟩ j

theorem late : Survives double 665 752 ∧
    Survives (.five false true true) 285 372 ∧
    Survives (.five true false true) 297 384 ∧
    Survives (.five true true true) 1305 1392 :=
  ⟨survives rfl (by decide) (by decide),survives rfl (by decide) (by decide),
    survives rfl (by decide) (by decide),survives rfl (by decide) (by decide)⟩
private theorem toggle (s r : Tape) (i : Nat)
    (e : load r=load s ^^^ 2^i) :
    Flare.Copy.flip (start s) (1+↑i)=start r := by
  funext j
  by_cases w : j≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,j= -↑u := ⟨(-j).toNat,by omega⟩
    rw [Flare.Copy.flip,if_neg (by omega),(ready _).1,(ready _).1]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,j=1+↑u := ⟨(j-1).toNat,by omega⟩
  rw [Flare.Copy.flip,start,start,seedRow,seedRow,Decade.east,Decade.east,e,
    Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=u
  · subst i
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false h,Bool.xor_false]


theorem edges (b c d : Bool) :
    Flare.Copy.flip (start (.four false c)) 92=start (.four true c) ∧
    Flare.Copy.flip (start (.four b false)) 89=start (.four b true) ∧
    Flare.Copy.flip (start (.five false c d)) 92=start (.five true c d) ∧
    Flare.Copy.flip (start (.five b false d)) 89=start (.five b true d) ∧
    Flare.Copy.flip (start (.five b c false)) 87=start (.five b c true) := by
  refine ⟨toggle _ _ 91 ?_,toggle _ _ 88 ?_,toggle _ _ 91 ?_,toggle _ _ 88 ?_,toggle _ _ 86 ?_⟩
  all_goals cases b <;> cases c <;> cases d <;> decide

theorem priority (b c : Bool) :
    Stable (start (.five b c false)) ∧
    alarm.eventually (Flare.Copy.flip (start (.five b c false)) 87) := by
  rw [(edges b c false).2.2.2.2]
  exact ⟨negative _ rfl,(eventual _).mpr rfl⟩

end Rule30.Quick.Stop.Free.Port.Pairs
