import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeExterior

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At most eighteen hold digits align all arithmetic programs to
the same absolute phase of one fixed periodic exterior. The
extra digits do not change either register.
-/

namespace Field.Wake.Pipeline
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Machine Machine.Finite

def idle : Nat → Script → Script
  | 0,p => p
  | n+1,p => .digit true false .hold::idle n p

def pack (p : Script) := idle ((9*widthOf p)%19) p

theorem harmless (n : Nat) (p : Script) (r : Registers) :
    (valid (idle n p) r ↔ valid p r) ∧ evaluate (idle n p) r=evaluate p r := by
  have a : (Op.digit true false .hold).change r=r := by
    obtain ⟨b,k⟩ := r
    cases b <;> rfl
  have h : (Op.digit true false .hold).permit r := by simp [Op.permit,Legal]
  induction n with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ n ih => rw [idle,Machine.Finite.valid,evaluate,a,and_iff_right h];exact ih

theorem wide (n : Nat) (p : Script) : widthOf (idle n p)=800*n+widthOf p := by
  induction n with
  | zero => simp [idle]
  | succ n ih => rw [idle,widthOf,Op.size,ih];omega

theorem aligned (p : Script) : widthOf (pack p)%152=0 := by
  have h : widthOf p%8=0 := by
    induction p with
    | nil => rfl
    | cons o t ih =>
      rw [widthOf]
      cases o <;> simp only [Op.size] <;> omega
  rw [pack,wide]
  omega

theorem fixed (p : Script) (c test : Bool) :
    (∀r : Int,0<r → row (setup (pack p) c test) r=false) ∧
    (∀r : Int,r≤ -↑(bound (pack p)) → row (setup (pack p) c test) r=stock ((-r).toNat+46)) := by
  refine ⟨fun r h => if_pos h,?_⟩
  intro r l
  rw [RingScan.row,if_neg (by omega)]
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (by omega : bound (pack p)≤(-r).toNat)
  rw [e]
  change drop (setup _ _ _) (bound (pack p)) u=_
  rw [exterior,stock,stream,stream]
  have h := aligned p
  rw [show (bound (pack p)+u+46)%152=u%152 by unfold bound;omega]

theorem run (p : Script) (c test : Bool) (l : valid p ⟨c,0⟩) (j : Nat) :
    Rule30.run (row (setup (pack p) c test)) (clock (pack p) (j+1)+9) (point (pack p) (j+1))=
      (!fire p c test) := by
  obtain ⟨a,g⟩ := harmless ((9*widthOf p)%19) p ⟨c,0⟩
  rw [signal (pack p) c test (a.mpr l),fire,fire,value,value,pack,g]

end Field.Wake.Pipeline

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
