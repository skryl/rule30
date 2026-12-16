import Rule30.PentaTollSwiftBootShort

/-! The shorter installation asks for one equality per group,
between the register at site 4 and an earlier tap at site −1.
This formulation has no reachability or phase test. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def source (w : List Token) (x : Row) (k : Nat) :=
  if k<3*n w then voice (trial w) k else voice x (k-3*n w)

def Match (w : List Token) (x : Row) :=
  ∀k,run x (417222*k) 4=source w x k

theorem origin (w : List Token) (k : Nat) : source w (armed w) k=voice (board w) k := by
  rw [source]
  split
  · rename_i h
    unfold voice
    apply cone (agree w)
    have r (i : Nat) : offset i≤69545 := by unfold offset;split <;> first | decide | split <;> decide
    have b := r (k%3)
    unfold length
    omega
  rename_i h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [Nat.add_sub_cancel_left,voice,voice,restart,←run_add,show (3*n w+i)/3=n w+i/3 by omega,
    show (3*n w+i)%3=i%3 by omega,Nat.mul_add,Nat.add_assoc]

theorem triple (w : List Token) (k r : Nat) (l : r<3) :
    run (armed w) (length*(3*k+r)) 4=run (armed w) (417222*k) 4 := by
  have a := align w
  rw [restart,←run_add,←run_add,←Nat.mul_add,
    show length*n w+417222*k=length*(n w+3*k) by unfold length;omega,
    (loaded w).data,(loaded w).data,show (n w+(3*k+r))/3=(n w+3*k)/3 by omega]

variable {w : List Token}

theorem returns (h : Match w (armed w)) (k r : Nat) (l : r<3) :
    run (armed w) (length*(3*(3*n w+k)+r)) 4=voice (armed w) k := by
  rw [triple w _ _ l,h,source,if_neg (by omega),Nat.add_sub_cancel_left]

theorem pipe (h : Match w (armed w)) :
    Nine.fixed.Pipe w (receive cards (menu w) (board w)) (voice (board w)) := by
  refine ⟨root w _,?_⟩
  intro k r l
  let j := n w+3*k+r
  have b : wire (menu w) (board w) j=voice (board w) k := by
    have g := (triple w k r l).trans ((h k).trans (origin w k))
    rw [restart,←run_add,←Nat.mul_add,(loaded w).data] at g
    rw [wire,current,show j=n w+(3*k+r) by unfold j;omega]
    exact g
  change (Nine.fixed.openAt j && wire (menu w) (board w) j)=true ↔ _
  rw [b,Bool.and_eq_true]
  by_cases e : voice (board w) k=true
  · have q : Nine.fixed.openAt (k/3)=true := ((Bool.and_eq_true _ _).mp (active (loaded w) k e)).1
    have o := Nine.Code.openCopy q r l
    have m := Nine.fixed.openPeriod (3*k+r) 1
    rw [Nat.mul_one] at m
    rw [show Nine.fixed.period+3*k+r=3*k+r+Nine.fixed.period by omega,m] at o
    rw [show j=3*k+r+Nine.fixed.period*w.length by unfold j n;omega,Nine.fixed.openPeriod,o]
  simp [e]

theorem firstWord (w : List Token) (x : Row) :
    Eye.record Nine.fixed.address (receive cards (menu w) x) 0 (n w)=w := by
  have t (i : Nat) (b : i≤w.length) :
      Eye.record Nine.fixed.address (receive cards (menu w) x) 0 (Nine.fixed.period*i)=w.take i := by
    induction i with
    | zero => rw [Nat.mul_zero];rfl
    | succ i ih =>
      have a : i<w.length := by omega
      have f := Nine.Code.once Nine.fixed.address _ _ _ _ (Nine.fixed.rootRange w[i]).2 (root w x i a)
      rw [Nat.mul_succ,Eye.merge,Nat.zero_add,ih (by omega),f,(Nine.fixed.fromRoot w[i] i).2,
        List.take_succ_eq_append_getElem a]
  rw [n,t _ (Nat.le_refl _),List.take_of_length_le (Nat.le_refl _)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
