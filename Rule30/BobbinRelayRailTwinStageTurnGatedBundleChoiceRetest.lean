import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceShared
import Rule30.BobbinRelayRailFifteenBranchPickFlipReset

/-!
A second rear decision after arithmetic. It resets the register and
writes the fresh zero bit into the input of an unbounded selector tail.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Retest

def payment (m : Nat) := 58+12*m
def balance (j m : Nat) := j-Rear.cost j*m
def flag (j m : Nat) := balance j m==0
def wire (m : Nat) (s : Tape) :=
  stock m (fillTrace (train pulse [] (payment m)) (Flip.Reset.stock s))
def input (x : Tape) (m : Nat) := passes (steps x 28) (15*payment m)
def output (x : Tape) (m : Nat) := passes (steps x 28) (15*payment m+4)
def gain (j m k : Nat) := (flag j m).toNat*k

variable {x s : Tape} {n i j B m k r : Nat} {a b : Bool}

theorem shift (h : Retained x n i (k+j) b) (t : drop x n=fillTrace (train pulse [] k) s) :
    Retained (passes x (15*k)) n (i+k) j b ∧ drop (passes x (15*k)) n=s := by
  have v := h.rear
  rw [←Choice.bitTrain] at v
  have e : train pulse (Flip.mark b) (k+j)=train pulse [] k++train pulse (Flip.mark b) j := by
    clear h v t
    induction k with
    | zero => simp [train]
    | succ k ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  rw [e] at v
  obtain ⟨u,w⟩ := At.take v
  have len (k : Nat) : (train pulse [] k).length=15*k := by rw [train_len];rfl
  rw [len,Choice.bitTrain] at w
  have z : steps (passes x (15*k)) (15*(i+k))=steps x (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add,cancel]
  rw [At,len] at u
  refine ⟨⟨?_,w⟩,Profile.restore _ u t⟩
  rw [Ahead,z,Nat.mul_add,Profile.join,reverse_cancel,u,h.front.1,append_train]
  exact ⟨rfl,h.front.2⟩

theorem ready (p : Reread.Ready x n (B+i) j a (wire m s))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) :
    Retained (input x m) (cut n m) (forward B m+(i-Rear.cost j)+payment m)
      (balance j m) (j==0) ∧ drop (input x m) (cut n m)=Flip.Reset.stock s := by
  obtain ⟨h,d⟩ := result p l
  rw [debit v] at h
  exact shift (k:=payment m) h d

theorem contact (p : Reread.Ready x n (B+i) j a (wire m s))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) :
    passes (steps x 28) (15*payment m+3) (cut n m+19)=flag j m := by
  obtain ⟨h,d⟩ := ready p l v
  rw [passes_add]
  exact Flip.Reset.contact h.rear d

theorem restart (p : Reread.Ready x n (B+i) j a (wire m s))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) :
    At (output x m) (cut n m+104) (Flip.line (flag j m) 0) ∧
      drop (output x m) (cut n m+104)=s := by
  obtain ⟨h,d⟩ := ready p l v
  rw [output,passes_add]
  exact Flip.Reset.restart h.rear d

theorem turn (h : At x n (Flip.line b j)) (d : drop x n=material) (k : Nat) :
    At x (n+1687*k) (Flip.line b (j+(11+b.toNat)*k)) ∧ drop x (n+1687*k)=material := by
  induction k generalizing n j with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    have e : drop x n=Stage.copies 1687 Twin.selector 1 material := by
      rw [material,Stage.fixed];exact d
    rw [Stage.copies,Stage.copies] at e
    obtain ⟨w,t⟩ := Stage.unpack e
    have q := ih (Choice.chosen h w) t
    rw [Nat.mul_succ,Nat.mul_succ,show n+(1687*k+1687)=n+1687+1687*k by omega,
      show j+((11+b.toNat)*k+(11+b.toNat))=j+11+b.toNat+(11+b.toNat)*k by omega]
    exact q

theorem repeated (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (k : Nat) :
    At (output x m) (cut n m+104+1687*k) (Flip.line (flag j m) (11*k+gain j m k)) ∧
      drop (output x m) (cut n m+104+1687*k)=material := by
  obtain ⟨h,d⟩ := restart p l v
  have z := turn h d k
  rw [Nat.zero_add,Nat.add_mul] at z
  exact z

end Retest

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
