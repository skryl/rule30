import Rule30.BobbinRelayRailTwinSelectRun
import Rule30.BobbinRelayRailTwinFrontSelect
import Rule30.BobbinRelayRailTwinSelectBoot
import Rule30.BobbinRelayRailTwinSample
import Rule30.BobbinRelayRailRecountOrigin

/-!
A generated bit controls only one end. Both inputs use a common
infinite repeat of the same literal command at the reference tick.
Only the one-cell causal comparison changes a running row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Control

def stock : Tape := fun i => selector (i%1687)
def seed (b : Bool) := prelude b stock
def base (b : Bool) := steps (seed b) 29
def ray (k : Nat) := 85+1687*k
def count (b : Bool) (k : Nat) := 2+(11+b.toNat)*k

theorem prepared (b : Bool) :
    At (base b) 86 (Flip.line b 2) ∧ state (push (base b)) 86=cold ∧ drop (base b) 86=stock := by
  unfold base seed
  rw [steps_add _ 2 27,generated]
  exact initial b stock

theorem plate (b : Bool) (k : Nat) :
    Window (base b) (ray k+1) 1687 selector := by
  intro i hi
  rw [show ray k+1+i=86+(1687*k+i) by unfold ray;omega]
  change drop (base b) 86 (1687*k+i)=_
  rw [(prepared b).2.2,stock,show (1687*k+i)%1687=i by omega]

theorem always (b : Bool) (k : Nat) :
    Ahead (base b) (ray k+1) (76*k) ∧ At (base b) (ray k+1) (Flip.line b (count b k)) := by
  induction k with
  | zero =>
    obtain ⟨h,t,_⟩ := prepared b
    exact ⟨⟨rfl,t⟩,h⟩
  | succ k ih =>
    have f : At (base b) (ray k+1) pulse := by
      have a := ih.2
      rw [count,show 2+(11+b.toNat)*k=1+(11+b.toNat)*k+1 by omega] at a
      exact (Flip.extra a).1
    rw [show ray (k+1)+1=ray k+1+1687 by unfold ray;omega,
      show count b (k+1)=count b k+11+b.toNat by unfold count;rw [Nat.mul_succ];omega,
      Nat.mul_succ]
    exact ⟨FrontSelect.active (by unfold ray;omega) f ih.1 (plate b k),chosen ih.2 (plate b k)⟩

theorem before (x : Tape) {n : Nat} (h : Rec.Ultimately (steps x n)) :
    Rec.Ultimately x := by
  have e (m : Nat) : Rec.Ultimately (passes (steps x n) m) := by
    induction m with
    | zero => exact h
    | succ m ih => exact Dispatch.Recount.Cycle.scanPeriod ih
  simpa only [reverse_cancel] using e n

theorem common : ∃m p,0<p ∧ ∀ b,Repeats (seed b) m p := by
  have g : Repeats (base false) 86 1687 := by
    intro i hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_assoc]
    change drop (base false) 86 (r+1687)=drop (base false) 86 r
    rw [(prepared _).2.2];simp [stock]
  obtain ⟨m,p,hp,r⟩ := before (seed false) (n:=29) ⟨_,_,by decide,g⟩
  refine ⟨m+29,p,hp,fun b i hi => ?_⟩
  rw [seed,←oneInput false b,replace,replace,if_neg (by omega),if_neg (by omega)]
  exact r _ (by omega)

def depth (k : Nat) := 15*(2+11*k)+1
def test (k : Nat) := date (ray k+1) (depth k)

theorem bit (b : Bool) (k : Nat) (l : 0<k) :
    atTime (base b) (test k) (ray k)=(!b) := by
  have h := (always b k).2
  rw [Flip.common] at h
  have g := (At.take (a:=Short.line (count b k)) (b:=[if b then cold else hot]) h).1
  have lt : 2+11*k≤count b k := by cases b <;> unfold count <;> simp <;> omega
  rw [test,observe _ _ _ _ (by unfold depth ray;omega) (by omega),depth,rear_sample g lt]
  cases b
  · exact beq_self_eq_true _
  · exact beq_eq_false_iff_ne.mpr (show 2+11*k≠2+12*k by omega)

theorem contact (b : Bool) (k : Nat) (l : 0<k) :
    run (row (seed b)) (29+test k) (↑(29+test k:Nat)-↑(ray k))=(!b) := by
  have r := bit b k l
  rw [run_eq,base,←steps_add,←run_eq] at r
  simpa only [atTime,Cascade.frame,Int.zero_add] using r

theorem switched (b v : Bool) (k : Nat) (l : 0<k) :
    atTime (replace (atTime (seed b) 2) 28 (!v)) (27+test k) (ray k)=(!v) := by
  rw [run_eq (seed b) 2,seed,generated,single,run_eq,steps_add]
  have e := bit v k l
  rw [run_eq,base,seed,steps_add _ 2 27,generated] at e
  exact e

end Control

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
