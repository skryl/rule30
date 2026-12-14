import Rule30.TideRoute

/-!
Undo a tick from right to left on any row with a blank right side.
The first 24 future substrate cells erase dependence on the two
starting bits of the inverse. Consequently every finite payload with
these exteriors can also be prepared at any prescribed future tick.
-/
namespace Rule30.Tide

def pull (v : Bool) (a : Bool × Bool) : Bool × Bool :=
  (v ^^ (a.1 || a.2),a.1)

def peel (v : Nat → Bool) (e : Bool × Bool) : Nat → Bool × Bool
  | 0 => e
  | n+1 => pull (v 0) (peel (fun i => v (i+1)) e n)

def ahead (y : Row) (i : Int) := fun n : Nat => y (i+1+↑n)

def piece (y : Row) (r i : Int) :=
  peel (ahead y i) (false,false) (r-i).toNat

def undo (y : Row) (r : Int) : Row := fun i => (piece y r i).1

variable {x y : Row} {r i : Int} {n t : Nat}

theorem shiftAhead (y : Row) (i : Int) :
    (fun k => ahead y i (k+1))=ahead y (i+1) := by
  funext k
  unfold ahead
  congr 1
  omega

theorem topPiece (y : Row) (h : r≤i) : piece y r i=(false,false) := by
  rw [piece,show (r-i).toNat=0 by omega,peel]

theorem advance (y : Row) (h : i<r) :
    piece y r i=pull (y (i+1)) (piece y r (i+1)) := by
  rw [piece,show (r-i).toNat=(r-(i+1)).toNat+1 by omega,peel,shiftAhead]
  simp only [ahead,Int.natCast_zero,Int.add_zero,piece]

theorem decoded (y : Row) (r i : Int) :
    piece y r i=(undo y r i,undo y r (i+1)) := by
  apply Prod.ext
  · rfl
  unfold undo
  by_cases h : i<r
  · rw [advance y h]
    rfl
  rw [topPiece _ (by omega),topPiece _ (by omega)]

theorem empty (y : Row) (h : r≤i) : undo y r i=false := by
  rw [undo,topPiece _ h]

theorem forward (h : ∀ k, r<k → y k=false) : step (undo y r)=y := by
  funext i
  rw [step]
  by_cases q : i≤r
  · have e := advance y (show i-1<r by omega)
    rw [show i-1+1=i by omega,decoded,decoded] at e
    have p := congrArg Prod.fst e
    dsimp only [pull] at p
    rw [p]
    simp [localRule,Bool.xor_assoc]
  rw [empty _ (by omega),empty _ (by omega),empty _ (by omega),h i (by omega)]
  rfl

theorem previous (h : y r=true) : undo y r (r-1)=true := by
  rw [undo,advance _ (by omega),show r-1+1=r by omega,h,topPiece _ (by omega)]
  rfl

theorem exactPeel (x : Row) (i : Int) (n : Nat) :
    peel (ahead (step x) i) (x (i+↑n),x (i+↑n+1)) n=(x i,x (i+1)) := by
  induction n generalizing i with
  | zero => simp [peel]
  | succ n ih =>
    rw [peel,shiftAhead,show i+↑(n+1:Nat)=i+1+↑n by omega,ih]
    simp [pull,ahead,step,localRule,Bool.xor_assoc]

theorem recover (h : ∀ k, r≤k → x k=false) : undo (step x) r=x := by
  funext i
  have q := exactPeel x i (r-i).toNat
  rw [h _ (by omega),h _ (by omega)] at q
  exact congrArg Prod.fst q

theorem samePeel {v w : Nat → Bool} (e : Bool × Bool)
    (h : ∀ j, j<n → v j=w j) : peel v e n=peel w e n := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [peel,peel,h 0 (by omega),ih (w:=fun i => w (i+1)) (by
      intro j a
      exact h (j+1) (by omega))]

set_option maxHeartbeats 1600000 in
private theorem synchronize (u : Fin 42) (a b : Bool) :
    (peel (fun k => ink (u.val+9+10*k)) (a,b) 24).1=ink u.val := by
  decide +revert +kernel

theorem wall (p : step x=y) (h : ∀ k, i<k → k≤i+24 → y k=substrate (t+1) k) :
    x i=substrate t i := by
  have f := exactPeel x i 24
  rw [p,samePeel _ (w:=fun k => ink (phase t i+9+10*k)) (by
    intro j a
    rw [ahead,h _ (by omega) (by omega),substrate,
      show phase (t+1) (i+1+↑j)=(phase t i+9+10*j)%42 by unfold phase;omega,
      reduced])] at f
  refine (congrArg Prod.fst f).symm.trans ?_
  exact synchronize ⟨_,small t i⟩ _ _

end Rule30.Tide
