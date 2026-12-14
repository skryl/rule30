import Rule30.MiniLong

/-!
Move the origin with the 28-tick record boundary. All completed
programs agree with the baseline on the left of that boundary.
The first 641 stages of each future have the same data on every
ray through -25694 in the new coordinate system.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Packet
open Ground (right EqualTo)

def front (r : Row) (k : Nat) : Row := fun i => right r (28*k) (i-40*k)

theorem forward (r : Row) (k t : Nat) (i : Int) :
    right (front r k) t i = right r (28*k+t) (i-40*k) := by
  rw [Ground.add]
  apply Spatial.cone
  intro l _
  rw [front,show i+l-40*(k:Int)=i-40*k+l by omega]

theorem nest (r : Row) (a k : Nat) : front (front r a) k = front r (a+k) := by
  funext i
  rw [front,forward,front,Nat.mul_add,show i-40*(k:Int)-40*a=i-40*↑(a+k:Nat) by omega]

theorem follow (r : Row) (k t : Nat) (i : Int) :
    right r (28*k+t) i = right (front r k) t (i+40*k) := by
  rw [forward]
  congr 1;omega

theorem standard (xs : Records) (x : Bool) (k : Nat) (hk : xs.length≤k) :
    EqualTo (front (row xs x) k) base (-4) := by
  have h := suffix xs x k
  rw [List.drop_eq_nil_of_le hk] at h
  have b : readAt base (-4) = inward fuel := suffix [] true 0
  intro i hi
  have a := read_equal (h.trans b.symm) (i-40*k+↑(28*k:Nat)) (by omega)
  rw [show i-40*(k:Int)+↑(28*k:Nat)-(-4-12*k)+(-4)=i by omega] at a
  exact a

theorem stock_front (k : Nat) : front stock k = stock := by
  funext i
  rw [front,rotated]
  exact shifted (by omega)

def Stable (r : Row) := ∀ k, EqualTo (front r k) base (-4)

theorem stable (xs : Records) (x : Bool) (k : Nat) (hk : xs.length≤k) :
    Stable (front (row xs x) k) := by
  intro n
  rw [nest]
  exact standard _ _ _ (by omega)

theorem stable_base : Stable base := fun k => standard [] true k (by simp)

theorem same (r : Row) (h : Stable r) (q t : Nat) (i : Int)
    (hi : i+40*q+2*t ≤ -4) : right r (28*q+t) i = right base t (i+40*q) := by
  rw [follow]
  exact Spatial.cone (fun _ _ => h q _ (by omega))

theorem common (r : Row) (h : Stable r) (t : Nat) (ht : t≤17948)
    (i : Int) (hi : i≤ -25694) : right r t i = right base t i := by
  let q := t/28
  let a := t%28
  have eq : t=28*q+a := by unfold q a;omega
  have fit : i+40*q+2*a≤ -4 := by unfold q a;omega
  rw [eq,same r h _ _ _ fit,same base stable_base _ _ _ fit]

theorem at_front (xs : Records) (x : Bool) (k : Nat) :
    let q := front (row xs x) k
    q (-3)=true ∧ q (-2)=eval xs x k ∧ guard q (-2) := by
  let q := front (row xs x) k
  have h := orbit xs x k
  have a := h.here
  have b := (active_iff (blank xs x) _ h.active.pos).mp h.active
  rw [Sweep.physical,show 8*k+(2+20*k)=2+28*k by omega,run_add,← row] at a
  rw [guard,show 8*k+(2+20*k)=2+28*k by omega,run_add,← row] at b
  dsimp only [front,right,guard]
  rw [show (-3:Int)-40*k+↑(28*k:Nat)=↑(2+28*k:Nat)-2*↑(2+20*k:Nat)-1 by omega,
    show (-2:Int)-40*k+↑(28*k:Nat)=↑(2+28*k:Nat)-2*↑(2+20*k:Nat) by omega,
    show (-2:Int)+1-40*k+↑(28*k:Nat)=↑(8*k:Nat)-↑(2+20*k:Nat)+1 by omega,
    show (-2:Int)+2-40*k+↑(28*k:Nat)=↑(8*k:Nat)-↑(2+20*k:Nat)+2 by omega,
    show (-2:Int)+3-40*k+↑(28*k:Nat)=↑(8*k:Nat)-↑(2+20*k:Nat)+3 by omega]
  rw [Prod.mk.injEq] at a
  exact ⟨a.1,a.2,b⟩

end Rule30.Diagonal.Packets.Mini.Contact
