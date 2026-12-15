import Rule30.DoubleLiveRouteWrite

/-!
The same comparison with the program in the first bead of each test.
For each unary depth the three groups are

    X·lt  X'  X     X·eq  X'  X     X·gt  0   X'
    Y'    0   0     Y     Y'  0     Y     Y'  0

Every other input comes from its own unary stream. The program passes
through site 1 a tick before the alarm. A write to this one cell selects
a full alternative orbit, including all subsequent detector evaluations.
-/
namespace Rule30.Double.Live.Route.Switched

def trainX (p : Program) (x : Nat) : Train := fun k =>
  let n := k/9
  let a := unary x n
  let d := unary x (n+1)
  match k%9 with
  | 0 => a && p n .lt
  | 3 => a && p n .eq
  | 6 => a && p n .gt
  | 1 | 4 | 8 => d
  | 2 | 5 => a
  | _ => false

def trainY (y : Nat) : Train := fun k =>
  let n := k/9
  match k%9 with
  | 0 | 4 | 7 => unary y (n+1)
  | 3 | 6 => unary y n
  | _ => false

theorem stopX (p : Program) (x : Nat) : Ends (trainX p x) (9*(x+1)) := by
  intro k l
  have a : unary x (k/9)=false := decide_eq_false (by omega)
  have d : unary x (k/9+1)=false := decide_eq_false (by omega)
  simp only [trainX,a,d,Bool.false_and]
  split <;> rfl

theorem stopY (y : Nat) : Ends (trainY y) (9*(y+1)) := by
  intro k l
  have a : unary y (k/9)=false := decide_eq_false (by omega)
  have d : unary y (k/9+1)=false := decide_eq_false (by omega)
  simp only [trainY,a,d]
  split <;> rfl

def job (p : Program) (x y w : Nat) : Job :=
  ⟨trainX p x,trainY y,9*(x+y+1),w,
    fun k l => stopX p x k (by omega),fun k l => stopY y k (by omega)⟩

/-- Both layouts give precisely the same firing slots, including
the six offsets where a match would straddle a test boundary. -/
theorem same (p : Program) (x y k : Nat) :
    matchAt (trainX p x) (trainY y) k ↔
      matchAt (Route.trainX p x) (Route.trainY y) k := by
  obtain ⟨n,i,l,rfl⟩ : ∃ n i, i<9 ∧ k=9*n+i := ⟨k/9,k%9,by omega,by omega⟩
  rw [Route.frame p x y n i l]
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [matchAt,trainX,trainY,Nat.add_assoc,Nat.mul_add_div (m:=9) (by decide),
      Nat.mul_add_mod,unary] <;> try omega
  · cases g : p n .lt <;> simp <;> omega
  · cases g : p n .eq <;> simp <;> omega
  · cases g : p n .gt <;> simp <;> omega

theorem report {z : Row} (p : Program) (x y t : Nat)
    (h : Fits z (trainX p x) (trainY y)) :
    alarm.fires (run z t) ↔ t=date x y ∧ p (min x y) (compare x y)=true := by
  rw [event h]
  simp only [same,Route.slot,date]
  constructor
  · rintro ⟨n,rfl,rfl,q⟩
    exact ⟨rfl,q⟩
  rintro ⟨rfl,q⟩
  exact ⟨_,rfl,rfl,q⟩

/-- Modify one entry at one depth. -/
def assign (p : Program) (n : Nat) (o : Ordering) (v : Bool) : Program :=
  fun i q => if i=n ∧ q=o then v else p i q

theorem at_bias (p : Program) (x n : Nat) (o : Ordering) (l : n≤x) :
    trainX p x (9*n+bias o)=p n o := by
  cases o <;> simp [trainX,bias,Nat.mul_add_div (m:=9) (by decide),Nat.mul_add_mod,unary,l]

theorem other (p : Program) (x n : Nat) (o : Ordering) (v : Bool) (k : Nat)
    (l : k≠9*n+bias o) : trainX p x k=trainX (assign p n o v) x k := by
  simp only [trainX,assign]
  split
  · rw [if_neg (by rintro ⟨e,rfl⟩;simp only [bias] at l;omega)]
  · rw [if_neg (by rintro ⟨e,rfl⟩;simp only [bias] at l;omega)]
  · rw [if_neg (by rintro ⟨e,rfl⟩;simp only [bias] at l;omega)]
  all_goals rfl

variable {z w : Row}

/-- A local edit gives the exact row of a different program. This
identity holds even on nonterminal tests and before spurious checks
could be ruled out by an argument about detector reachability. -/
theorem reprogram (p : Program) (x y n : Nat) (o : Ordering) (v : Bool)
    (l : n≤x) (h : Fits z (trainX p x) (trainY y))
    (f : Fits w (trainX (assign p n o v) x) (trainY y)) (r : ∀ i>0, z i=w i) :
    write (run z (64*(9*n+bias o)+58)) v=run w (64*(9*n+bias o)+58) := by
  have e := write_eq h f r (other p x n o v)
  rw [at_bias _ x n o l,show assign p n o v n o=v by simp [assign]] at e
  exact e

/-- The original site carries the exact instruction bit. -/
theorem live (p : Program) (x y n : Nat) (o : Ordering)
    (l : n≤x) (h : Fits z (trainX p x) (trainY y)) :
    run z (64*(9*n+bias o)+58) 1=p n o := by rw [first h,at_bias _ _ _ _ l]

/-- One site is sufficient to reverse any active branch. The only
possible hit in the entire subsequent orbit is one tick later. -/
theorem steer (p : Program) (x y : Nat) (v : Bool) (t : Nat)
    (h : Fits z (trainX p x) (trainY y)) :
    alarm.fires (run (write (run z (date x y-1)) v) t) ↔ t=1 ∧ v=true := by
  let q := assign p (min x y) (compare x y) v
  let w : Row := fun i => if i≤0 then seed (trainX q x) (trainY y) 0 i else z i
  have f : Fits w (trainX q x) (trainY y) := by
    intro i
    rw [show w (-↑i)=seed (trainX q x) (trainY y) 0 (-↑i) by simp [w]]
    exact fits_seed _ _ _ i
  have r : ∀ i>0, z i=w i := by intro i l;simp [w,(show ¬ i≤0 by omega)]
  have e : write (run z (date x y-1)) v=run w (date x y-1) :=
    reprogram p x y (min x y) (compare x y) v (by omega) h f r
  rw [e,← run_add,report q x y _ f,show q (min x y) (compare x y)=v by simp [q,assign]]
  exact and_congr (by unfold date;omega) Iff.rfl

end Rule30.Double.Live.Route.Switched
