import Rule30.RingReleaseSweepBoard

/-! A different, nonlinear function may be installed at each address.
After k arrivals, each earlier port displays the composition of the
gates between the new arrival and that port, inclusive. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

variable (f : Program) (e : Tape)
def data (j : Nat) := (f j).bit ^^ e j
def applyGate (j : Nat) (v : Bool) := (f j).gate.eval v (data f e j)
def fold (j : Nat) : Nat → Bool → Bool
  | 0, v => v
  | k+1, v => if j≤k then fold j k (applyGate f e k v) else v

def answer (j k : Nat) := fold f e j (k+1) false
def target (n j : Nat) := size n-size j-1
def pin (n j : Nat) := size n-size (j+1)+tap (delay j)

variable {j k n : Nat}

theorem idle (j : Nat) (v : Bool) : fold f e j j v=v := by
  cases j with
  | zero => rfl
  | succ j => rw [fold,if_neg (by omega)]

theorem step (l : j≤k) (v : Bool) :
    fold f e j (k+1) v=applyGate f e j (fold f e (j+1) (k+1) v) := by
  induction k generalizing v with
  | zero => rw [show j=0 by omega,fold,if_pos (by omega),idle,idle]
  | succ k ih =>
    by_cases h : j=k+1
    · rw [h,fold,if_pos (by omega),idle,idle]
    rw [fold,if_pos l,ih (by omega)]
    conv => rhs;rw [fold,if_pos (by omega)]

theorem through (m : Nat) (x : Tape) (r : Nat) (q : Bool) (h : state x r=digit q)
    (a : ∀i<size m,x (r+i)=memory f e m i) (j : Nat) (l : j≤m) :
    state x (r+(size m-size j))=digit (fold f e j m q) := by
  induction m generalizing q r with
  | zero => rw [show j=0 by omega,Nat.sub_self,Nat.add_zero,fold,h]
  | succ m ih =>
    by_cases p : j=m+1
    · rw [p,idle,Nat.sub_self,Nat.add_zero,h]
    have u : j≤m := by omega
    let w := width (delay m)
    have b : size (m+1)=w+size m := extent m
    have g : state x (r+w)=digit (applyGate f e m q) := by
      apply transfer (d:=delay m) (s:=f m) (e:=e m) q h
      intro i v
      change i<w at v
      rw [a i (by omega),memory,left _ _ v];rfl
    have y (i : Nat) (k : i<size m) : x (r+w+i)=memory f e m i := by
      rw [Nat.add_assoc,a _ (by omega),memory,right]
    have := longer u
    rw [show r+(size (m+1)-size j)=r+w+(size m-size j) by omega,ih _ _ g y u,fold,if_pos u]

theorem seen (l : j≤k) :
    passes (board f e (k+1)) (depth k+1) (target (k+1) j)=answer f e j k := by
  let x := passes (board f e (k+1)) (depth k)
  have d := earlier (show j<k+1 by omega)
  have h := through f e (k+1) x 0 false rfl
    (fun i u => by rw [Nat.zero_add];exact exposed _ _ _ _ u) j (by omega)
  rw [Nat.zero_add] at h
  rw [passes,scan,target,show size (k+1)-size j-1+1=size (k+1)-size j by omega]
  change (state x _).bit=_
  rw [h,answer]
  cases fold f e j (k+1) false <;> rfl

theorem read (l : j≤k) (u : k<n) :
    passes (board f e n) (depth k+1) (target n j)=answer f e j k := by
  have a := earlier (show j<k+1 by omega)
  have b := longer (show k+1≤n from u)
  have r := later (show k<k+1 by omega)
  rw [show target n j=size n-size (k+1)+target (k+1) j by unfold target;omega,
    intact _ _ (show k+1≤n from u) (by omega),seen f e l]

end Rule30.RingRelease.Sweep
