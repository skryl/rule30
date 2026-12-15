import Rule30.ForwardLoomGridScale

/-! Collapse any population of V tokens that fits under a binary
place. Its phase at the end of the collapse also accounts for the
entire time correction. -/
namespace Rule30.ForwardLoom.Fold
open Grid (Runs)
open Grid.Runs
open Spark.Source (group tape cfg bank pop)

def carry (p b : Int) : Runs := ⟨p,0,b,0,0,0,0⟩
def swap : Runs := ⟨0,2,-2,0,0,0,0⟩
def corePair (m : Int) : Runs := ⟨0,2*m,m,0,0,0,0⟩

theorem one {p : Int} (h : 0≤p) (l : p≤1) (b : Int) :
    (carry p b).down=carry ((p+b)%2) ((p+b)/2) := by
  simp only [carry,down,sum]
  congr 1 <;> omega

theorem cost {p : Int} (h : 0≤p) (l : p≤1) (b : Int) :
    (carry p b).fee= -2*((p+b)%2-p) := by
  rw [fee,one h l]
  simp only [carry,sum];omega

theorem shrink (j : Nat) {p b : Int} (h : 0≤p) (l : p≤1)
    (a : 0<p+b) (d : p+b≤2^j) (u : 0≤b) :
    ∃q,0≤q ∧ q≤1 ∧ (carry p b).jump j=carry q (1-q) ∧
      (carry p b).bill j= -2*(q-p) := by
  induction j generalizing p b with
  | zero =>
    rw [Int.pow_zero] at d
    exact ⟨p,h,l,by rw [jump,show 1-p=b by omega],by rw [bill];omega⟩
  | succ j ih =>
    rw [Int.pow_succ] at d
    obtain ⟨q,v,w,k,e⟩ := ih (p:=(p+b)%2) (b:=(p+b)/2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨q,v,w,by rw [jump,one h l,k],by rw [bill,cost h l,one h l,e];omega⟩

theorem finalThree (q : Int) (h : 0≤q) (l : q≤1) (y : Runs) (p : y.p=0) :
    Chain (((carry q (1-q)).layer swap 1).layer y (2^3)) y (-4+2*q) := by
  have d := descend ((carry q (1-q)).layer swap 1) y 3
  have k : empty.layer y 1=y := by
    cases y;simp only [layer,empty,Int.one_mul,Int.zero_add];congr 1;exact p.symm
  have e : ((carry q (1-q)).layer swap 1).jump 3=empty ∧
      ((carry q (1-q)).layer swap 1).bill 3= -4+2*q := by
    obtain rfl|rfl : q=0 ∨ q=1 := by omega
    all_goals decide
  rwa [e.1,e.2,k] at d

theorem advance (j : Nat) {b : Int} (v : 0<b) (w : b≤2^j) (y : Runs) (p : y.p=0) :
    Chain ((carry 0 b).layer (swap.layer y (2^3)) (2^j)) y (-4) := by
  obtain ⟨q,h,l,u,a⟩ := shrink j (p:=0) (b:=b) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have d := descend (carry 0 b) (swap.layer y (2^3)) j
  rw [u,a,overlay _ _ _ _ 1,Int.one_mul] at d
  have f := d.thenStep (finalThree q h l y p)
  rwa [show -2*(q-0)+(-4+2*q)= -4 by omega] at f

theorem baseDrain (m : Nat) : (corePair m).drains (-4*(pop m:Int)) := by
  have z : (corePair m).row=bank m 0 := by
    simp only [row,corePair,bank,tape,show (0:Int).toNat=0 from rfl,group.eq_1,List.append_nil,
      Nat.add_zero]
    apply congrArg (cfg 0)
    congr 2
  have := Spark.Source.popSmall m
  refine ⟨by simp only [sum,corePair];omega,?_⟩
  rw [z,show (4*(corePair m).sum + -4*(pop m:Int)).toNat=Spark.Source.time m 0 by
    simp only [sum,corePair,Spark.Source.time];omega]
  exact Spark.Source.drains m 0 (by decide)

end Rule30.ForwardLoom.Fold
