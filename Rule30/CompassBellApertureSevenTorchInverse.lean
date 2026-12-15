import Rule30.CompassBellApertureSevenRotorOrder

/-!
On the period-15 ether, any finite target patch has a finite
predecessor on the preceding phase. The right end moves one cell
to the left. Eighteen untouched target cells suffice to restore the
ether on the left, independently of the pair used to start the scan.
-/
namespace Rule30.Watched.Control.Seven.Edge.Torch

abbrev Pair := Bool × Bool
def pair (x : Row) (i : Int) : Pair := (x i,x (i+1))
def prior (b : Bool) (p : Pair) : Pair := (b ^^ (p.1 || p.2),p.1)
def recover (y : Row) (i : Int) : Nat → Pair → Pair
  | 0,p => p
  | n+1,p => prior (y (i+1)) (recover y (i+1) n p)

theorem backward (x : Row) (i : Int) (n : Nat) :
    recover (step x) i n (pair x (i+↑n))=pair x i := by
  induction n generalizing i with
  | zero => simp [recover]
  | succ n ih =>
    rw [recover,show i+↑(n+1:Nat)=i+1+↑n by omega,ih]
    simp [step,pair,prior,localRule]

theorem localTarget (p : Pair) (y z : Row) (i j : Int) (n : Nat)
    (same : ∀ k : Nat,k<n → y (i+1+↑k)=z (j+1+↑k)) :
    recover y i n p=recover z j n p := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have a := same 0 (by omega)
    simp at a
    rw [recover,recover,a,ih (i+1) (j+1)]
    intro k l
    rw [show i+1+1+↑k=i+1+↑(k+1:Nat) by omega,
      show j+1+1+↑k=j+1+↑(k+1:Nat) by omega,same _ (by omega)]

set_option maxHeartbeats 50000000

theorem synchronized (d : Fin 7) (j : Fin 15) (a b : Bool) :
    recover (wall (d.val+1)) j.val 18 (a,b)=pair (wall d.val) j.val := by
  decide +revert +kernel

theorem restored (x : Row) (i : Int) (d : Nat)
    (h : ∀ k : Nat,k<18 → step x (i+1+↑k)=wall (d+1) (i+1+↑k)) :
    x i=wall d i := by
  let u : Fin 7 := ⟨d%7,by omega⟩
  let j : Fin 15 := ⟨(i%15).toNat,by omega⟩
  have r := localTarget (pair x (i+↑(18:Nat))) (step x) (wall (u.val+1)) i j.val 18
    (by
      intro k l
      rw [h _ l,wall,wall]
      have a : u.val=d%7 := rfl
      have b : (↑j.val:Int)=i%15 := by unfold j;simp;omega
      rw [b,show (u.val+1)%7=(d+1)%7 by omega,
        show (i%15+1+↑k)%15=(i+1+↑k)%15 by omega])
  rw [backward] at r
  have z := r.trans (synchronized u j _ _)
  have t : x i=wall u.val j.val := congrArg Prod.fst z
  rw [t,wall,wall]
  have b : (↑j.val:Int)=i%15 := by unfold j;simp;omega
  unfold u
  rw [b,Int.emod_emod];simp

def start (d : Nat) (m : Int) (y : Row) (i : Int) : Pair :=
  if i<m then recover y i (m-i).toNat (pair (wall d) m) else pair (wall d) i

def before (d : Nat) (m : Int) (y : Row) : Row := fun i => (start d m y i).1

theorem previous (d : Nat) (m : Int) (y : Row) (i : Int) (h : i<m) :
    start d m y i=prior (y (i+1)) (start d m y (i+1)) := by
  rw [start,if_pos h,show (m-i).toNat=(m-(i+1)).toNat+1 by omega,recover]
  by_cases a : i+1<m
  · rw [start,if_pos a]
  rw [start,if_neg a,show i+1=m by omega,show (m-m).toNat=0 by omega,recover]

theorem second (d : Nat) (m : Int) (y : Row) (i : Int) :
    (start d m y i).2=before d m y (i+1) := by
  by_cases l : i<m
  · rw [previous _ _ _ _ l];rfl
  rw [before,start,if_neg l,start,if_neg (by omega)];rfl

theorem inverseStep (d : Nat) (m : Int) (y : Row)
    (h : ∀ i,m<i → y i=wall (d+1) i) : step (before d m y)=y := by
  funext i
  rw [step]
  by_cases l : m<i
  · rw [h i l,←behind]
    simp only [before,start,if_neg (show ¬i-1<m by omega),if_neg (show ¬i<m by omega),
      if_neg (show ¬i+1<m by omega),pair]
  rw [before,previous _ _ _ _ (by omega),Int.sub_add_cancel]
  simp only [prior,localRule,second,before,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

structure Outside (y : Row) (d : Nat) (l m : Int) : Prop where
  lower : ∀ i,i≤l → y i=wall d i
  upper : ∀ i,m<i → y i=wall d i

theorem Outside.inverse {d : Nat} {l m : Int} {y : Row} (h : Outside y (d+1) l m) :
    step (before d m y)=y ∧ Outside (before d m y) d (l-18) (m-1) := by
  have w := inverseStep d m y h.upper
  refine ⟨w,?_,?_⟩
  · intro i b
    apply restored
    intro k v
    rw [w,h.lower _ (by omega)]
  intro i v
  rw [before,start,if_neg (by omega)];rfl

end Rule30.Watched.Control.Seven.Edge.Torch
