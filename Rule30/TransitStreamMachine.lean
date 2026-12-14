import Rule30.TransitStreamRun

/-!
One fixed periodic left background and a blank right background.
The active command moves three cells left every four ticks. Each
result drives the next write, including the infinite continuation.
-/
namespace Rule30.Transit.Stream.Code

def ground (j : Int) := base ((-1-j)%123).toNat

def seed (rs : List Pair) (c : Pair) : Row := fun j =>
  if j<0 then tape rs (-1-j).toNat else
  if j=0 then c.1 else if j=1 then c.2 else false

theorem ground.period (j : Int) : ground (j+123)=ground j := by
  rw [ground,ground,show (-1-(j+123))%123=(-1-j)%123 by omega]

theorem base.mod (k : Nat) : base (k%123)=base k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k<123
    · rw [Nat.mod_eq_of_lt e]
    have r := ih (k-123) (by omega)
    rw [show k%123=(k-123)%123 by omega,r,← periodic (k-123),Nat.sub_add_cancel (by omega)]

theorem left (rs : List Pair) (c : Pair) (j : Int) (lo : j< -↑(123*rs.length)) :
    seed rs c j=ground j := by
  let i := (-1-j-↑(123*rs.length)).toNat
  have e : (-1-j).toNat=123*rs.length+i := by unfold i;omega
  have f : ((-1-j)%123).toNat=i%123 := by unfold i;omega
  rw [seed,if_pos (by omega),e,patch,ground,f,base.mod]

theorem right (rs : List Pair) (c : Pair) (j : Int) (hi : 1<j) :
    seed rs c j=false := by
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem init (rs : List Pair) (c : Pair) :
    Loaded (seed rs c) 0 (tape rs) ∧ cells (seed rs c) 0=c := by
  constructor
  · intro i
    rw [seed,if_pos (by omega),show ((-1:Int)-(0-1-↑i)).toNat=i by omega]
  simp [cells,seed]

def read (x : Row) (k : Nat) := cells (run x (4*k)) (-↑(3*k))

theorem machine (rs : List Pair) (c : Pair) (k : Nat) :
    read (seed rs c) k=state rs c k := by
  have e := (execute rs (init rs c).1 k).2
  rw [(init rs c).2,cells,Ruler.frame] at e
  rw [read,cells,show -↑(3*k)=0-↑(7*k)+↑(4*k) by omega,
    show (0:Int)-↑(7*k)+↑(4*k)+1=0-↑(7*k)+1+↑(4*k) by omega]
  exact e

def runList : List Pair → Pair → Pair
  | [], c => c
  | r::rs, c => runList rs (perform r c)

theorem after (rs : List Pair) (c : Pair) (k : Nat) :
    state rs c (rs.length+k)=state [] (runList rs c) k := by
  induction rs generalizing c with
  | nil => simp [runList]
  | cons r rs ih => rw [List.length_cons,Nat.succ_add,state,runList,ih]

def zeroState : Pair := (false,false)
def high : Pair := (true,true)
def fixedPoint : Pair := (false,true)

theorem stationary (k : Nat) : state [] fixedPoint k=fixedPoint := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem alternating (k : Nat) :
    state [] zeroState (2*k)=zeroState ∧ state [] zeroState (2*k+1)=high := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => rw [Nat.mul_succ];exact ih

/-- The last computed pair selects a fixed output or a two-cycle.
Both possibilities have unboundedly many physical writes. -/
theorem branch (rs : List Pair) (c : Pair) :
    let y := seed rs c
    let m := rs.length
    (runList rs c=fixedPoint → ∀ k, read y (m+k)=fixedPoint) ∧
    (runList rs c≠fixedPoint → ∃ j, j≤1 ∧ ∀ k,
      read y (m+(j+2*k))=zeroState ∧ read y (m+(j+2*k+1))=high) := by
  dsimp only
  constructor
  · intro e k
    rw [machine,after,e,stationary]
  intro e
  have a : runList rs c=zeroState ∨ perform high (runList rs c)=zeroState :=
    (show ∀ u v : Bool, (u,v) ≠ fixedPoint →
      (u,v)=zeroState ∨ perform high (u,v)=zeroState by decide) _ _ e
  rcases a with q|q
  · refine ⟨0,by decide,fun k => ?_⟩
    simp only [machine,after,q,Nat.zero_add]
    exact alternating k
  refine ⟨1,by decide,fun k => ?_⟩
  simp only [machine,after,show 1+2*k=2*k+1 by omega]
  change state [] (perform high (runList rs c)) (2*k)=zeroState ∧
    state [] (perform high (runList rs c)) (2*k+1)=high
  rw [q];exact alternating k

end Rule30.Transit.Stream.Code
