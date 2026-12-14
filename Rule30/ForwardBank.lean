import Rule30.Dual

/-!
An expanding family of simultaneous register windows. At each visit a
new 110-ray window opens, retaining every old window on the same rays.
The schedule is independent of the data and all register operations.
The return applies to arbitrary tapes, even after a local replacement.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

/-- One active pair, an instruction and its output register. -/
def cover (D k : Nat) := 110*D+address k+110

def slot (D : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => slot D n+2^cover D (slot D n)

def base (D n : Nat) := 110*D+address (slot D n)

def span (D n : Nat) := cover D (slot D n)

def count (D n r : Nat) := 6*slot D n+r

/-- Include the next register in the observation window already at
the current sample. This gives time for a diagnostic of the handoff. -/
def stamp (D n r : Nat) := sample (slot D (n+1)+2*D) (count D n r)

def frame (D : Nat) (x : Tape) (n r : Nat) := atTime x (stamp D n r)

variable (D : Nat)

theorem gap (n : Nat) : slot D n+110 < slot D (n+1) := by
  rw [slot]
  have a : cover D (slot D n)<2^cover D (slot D n) := Nat.lt_two_pow_self
  unfold cover at *
  omega

theorem ordered {n m : Nat} (h : n≤m) : slot D n≤slot D m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih => change slot D n≤slot D (m+1); have := gap D m; omega

theorem distinct {n m : Nat} (h : n<m) : base D n+110≤base D m := by
  have a := gap D n
  have b := ordered D (show n+1≤m by omega)
  unfold base address
  omega

theorem wider {n m : Nat} (h : n≤m) : span D n≤span D m := by
  have a := ordered D h
  unfold span cover address
  omega

theorem bound (n r : Nat) : span D (n+1)≤width (slot D (n+1)+2*D) (count D n r) := by
  unfold span cover address width Loop.span
  omega

theorem within (n r j : Nat) (a : j<span D (n+1)) :
    j<width (slot D (n+1)+2*D) (count D n r) := Nat.lt_of_lt_of_le a (bound D n r)

theorem longer {h k : Nat} (e : h≤k) (r : Nat) : sample h r≤sample k r := by
  by_cases z : r=0
  · simp [z,sample]
  rw [sample,sample,if_neg z,if_neg z,Loop.clock,Loop.clock,
    if_neg (by omega),if_neg (by omega),date,date]
  have p := Nat.pow_le_pow_right (by decide : 0<2)
    (show Loop.span (3*(h+1)+r) ≤ Loop.span (3*(k+1)+r) by unfold Loop.span;omega)
  have q : Loop.span (3*(h+1)+r)<2^Loop.span (3*(h+1)+r) := Nat.lt_two_pow_self
  have w : 3*(h+1)+r≤Loop.span (3*(h+1)+r) := by unfold Loop.span; omega
  omega

theorem chronology {n m r s : Nat} (h : n≤m) (e : count D n r≤count D m s) :
    stamp D n r≤stamp D m s := by
  exact Nat.le_trans (increasing _ _ _ e) (longer (Nat.add_le_add_right (ordered D (Nat.succ_le_succ h)) (2*D)) _)

theorem local_order (n r : Nat) : stamp D n r<stamp D n (r+1) := by
  rw [stamp,stamp,count,count,← Nat.add_assoc]
  exact rising _ _

theorem interval (n : Nat) : stamp D n 6<stamp D (n+1) 0 := by
  have a := gap D n
  exact Nat.lt_of_lt_of_le (local_order D n 6)
    (chronology D (by omega) (by unfold count;omega))

theorem timed (x : Tape) (n r j : Nat) (a : j<span D (n+1)) :
    frame D x n r j=passes x (count D n r) j :=
  observed _ _ _ _ (within D n r j a)

theorem physical (x : Tape) (n r j : Nat) :
    frame D x n r j=run (row x) (stamp D n r) ((stamp D n r:Int)-↑j) := by
  rw [frame,atTime,Cascade.frame]
  simp

theorem pass_period (x : Tape) (d t j : Nat) (h : j<d) :
    passes x (t+2^d) j=passes x t j := by
  rw [passes_add]
  have e := cyclic (passes (passes x t) (2^d)) 0 d j h
  rw [Nat.zero_add,cancel,steps] at e
  exact e.symm

theorem align (x : Tape) (n r j : Nat) (h : j<span D n) :
    passes x (count D (n+1) r) j=passes x (count D n r) j := by
  have u (l : Nat) :
      passes x (count D n r+l*2^span D n) j=passes x (count D n r) j := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,pass_period _ _ _ _ h,ih]
  rw [show count D (n+1) r=count D n r+6*2^span D n by
    unfold count span;rw [slot,Nat.mul_add];omega]
  exact u _

theorem aligned (x : Tape) {n m : Nat} (a : n≤m) (r j : Nat) (h : j<span D n) :
    passes x (count D m r) j=passes x (count D n r) j := by
  induction a with
  | refl => rfl
  | step e ih => rw [align D _ _ _ _ (Nat.lt_of_lt_of_le h (wider D e)),ih]

theorem retained (x : Tape) {n m : Nat} (a : n≤m) (r j : Nat) (h : j<span D n) :
    frame D x m r j=frame D x n r j := by
  rw [timed D _ _ _ _ (Nat.lt_of_lt_of_le h (wider D (by omega))),
    timed D _ _ _ _ (Nat.lt_of_lt_of_le h (wider D (by omega))),aligned D x a _ _ h]

/-- Transfer from an arbitrary tape at the earlier sample. -/
theorem elapsed (y : Tape) {n m r s l j : Nat} (a : n≤m)
    (b : count D m s=count D n r+l) (h : j<span D (n+1)) :
    atTime y (stamp D m s-stamp D n r) j=passes y l j := by
  let x := steps y (count D n r)
  have old (i : Nat) (u : i≤j) : y i=frame D x n r i := by
    rw [timed D _ _ _ _ (by omega),show x=steps y (count D n r) from rfl,reverse_cancel]
  have e : stamp D n r≤stamp D m s := chronology D a (by omega)
  have fresh : j<span D (m+1) := Nat.lt_of_lt_of_le h (wider D (by omega))
  have same (u : Nat) : atTime y u j=atTime (frame D x n r) u j := by
    rw [run_eq,run_eq]
    exact local_steps _ _ (fun _ t _ => old _ t)
  rw [same,frame,following,Nat.add_sub_of_le e]
  change frame D x m s j=_
  rw [timed D _ _ _ _ fresh,b,passes_add,show x=steps y (count D n r) from rfl,reverse_cancel]

theorem restored (y : Tape) {n m : Nat} (a : n≤m) (r j : Nat) (h : j<span D n) :
    atTime y (stamp D m r-stamp D n r) j=y j := by
  have w : count D n r≤count D m r := by unfold count; have := ordered D a;omega
  obtain ⟨l,b⟩ := Nat.exists_eq_add_of_le w
  rw [elapsed D y a b (Nat.lt_of_lt_of_le h (wider D (by omega)))]
  have e := aligned D (steps y (count D n r)) a r j h
  rw [b,passes_add,reverse_cancel] at e
  exact e

end Rule30.Twin.Dual.Bank
