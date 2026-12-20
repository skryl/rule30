import Rule30.RingReleaseBoard

/-! Every old register receives the new product. The next register
receives that product by itself. At any fixed stage the bank holds
independent bits, in the triangular basis of suffix parities. -/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1000000

def value (f : Program) (j : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if j≤n then product (f n) ^^ value f j n else false

def target (n j : Nat) := size n-size j-1

theorem earlier {j n : Nat} (l : j<n) : size j<size n := by
  have h := longer (show j+1≤n by omega)
  rw [extent,width] at h;omega

theorem atHome (f : Program) (j : Nat) : value f j j=false := by
  cases j with
  | zero => rfl
  | succ j => rw [value,if_neg (by omega)]

theorem latest (f : Program) (j : Nat) : value f j (j+1)=product (f j) := by
  rw [value,if_pos (by omega),atHome];simp

theorem through (f : Program) (n : Nat) (x : Tape) (r : Nat) (q : Bool)
    (e : state x r=digit q) (a : ∀i<size n,x (r+i)=memory f n i) (j : Nat) (l : j≤n) :
    state x (r+(size n-size j))=digit (q ^^ value f j n) := by
  induction n generalizing q r with
  | zero => rw [show j=0 by omega,Nat.sub_self,Nat.add_zero,value,Bool.xor_false,e]
  | succ n ih =>
    by_cases p : j=n+1
    · rw [p,atHome,Nat.sub_self,Nat.add_zero,Bool.xor_false,e]
    have u : j≤n := by omega
    let w := width (delay n)
    have b : size (n+1)=w+size n := extent n
    have h := transfer (delay n) (f n) q x r e (fun i h => by
      change i<w at h
      rw [a i (by omega),memory,left _ _ h])
    have v (i : Nat) (k : i<size n) : x (r+w+i)=memory f n i := by
      rw [Nat.add_assoc,a _ (by omega),memory,right]
    have := longer u
    rw [show r+(size (n+1)-size j)=r+w+(size n-size j) by omega,
        ih _ _ h v u,value,if_pos u,Bool.xor_assoc]

theorem seen (f : Program) (n j : Nat) (l : j≤n) :
    passes (board f (n+1)) (delay n+1) (target (n+1) j)=value f j (n+1) := by
  let x := passes (board f (n+1)) (delay n)
  have d := earlier (show j<n+1 by omega)
  have h := through f (n+1) x 0 false rfl
    (fun i k => by rw [Nat.zero_add];exact exposed _ _ _ k) j (by omega)
  rw [Nat.zero_add,Bool.false_xor] at h
  rw [passes,scan,target,show size (n+1)-size j-1+1=size (n+1)-size j by omega]
  change (state x _).bit=_
  rw [h]
  cases value f j (n+1) <;> rfl

theorem read (f : Program) (n k j : Nat) (l : j≤k) (u : k<n) :
    passes (board f n) (delay k+1) (target n j)=value f j (k+1) := by
  have a := earlier (show j<k+1 by omega)
  have b := longer (show k+1≤n by omega)
  have r : delay k+1≤delay (k+1) := later (by omega)
  rw [show target n j=size n-size (k+1)+target (k+1) j by unfold target;omega,
    intact f (by omega) r,seen _ _ _ l]

end Rule30.RingRelease
