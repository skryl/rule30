import Rule30.TrackSpoolDepth

/-! The same finite layout at each scale N. A positive bank displays
N active pairs and a complementary bank has room for up to 2N
singletons. Every Y control is fresh relative to the preceding X
boundary. Its four emitting marks meet the next X letters in order. -/
namespace Rule30.TrackSpool.Depth
open Front
set_option Elab.async false

def boundary (n : Nat) (y : Bool) := if y then 24*n-1 else 12*n
def date (n : Nat) (y : Bool) := stamp (boundary n y)
def rank (n : Nat) (y : Bool) (i r : Nat) : Nat :=
  if y then
    if r=0 then 13*n+i else 20*n+4*i+(r-1)
  else if 2*i+r+1=2*n then 12*n else 10*n+2*i+r
def inverse (n : Nat) (y : Bool) (i : Nat) : Nat :=
  if y then (if i%2=0 then 16*n+i/2 else 20*n+i/2) else 10*n+i
def bright (z : Int) (n : Nat) (y : Bool) (i r : Nat) :=
  site z (boundary n y) (rank n y i r)
def dark (z : Int) (n : Nat) (y : Bool) (i : Nat) :=
  site z (boundary n y) (inverse n y i)+3
def zero (z : Int) (n : Nat) (y : Bool) (i r : Nat) :=
  Front.base z (boundary n y)+↑(320*i+5*r+1)
def phaseAt (z : Int) (n : Nat) (y : Bool) := Front.base z (boundary n y)+5

variable {n m i j r s : Nat} {y : Bool}

theorem timing (h : 0<n) :
    boundary n false<boundary n true ∧ boundary n true+1=boundary (n*2) false := by
  simp only [boundary,Bool.false_eq_true,↓reduceIte];omega

theorem strictly (l : i<j) : stamp i<stamp j := by
  have e := Front.ordered l
  unfold stamp
  omega

theorem dates (h : 0<n) : date n false<date n true ∧ date n true<date (n*2) false := by
  have t := timing h
  exact ⟨strictly t.1,strictly (by omega)⟩

theorem brightFits (l : i<n) (a : r<(if y then 5 else 2)) :
    rank n y i r≤boundary n y := by
  cases y <;> simp only [rank,boundary,Bool.false_eq_true,↓reduceIte] at * <;> split <;> omega

theorem darkFits (l : i<2*n) : inverse n y i≤boundary n y := by
  cases y <;> simp only [inverse,boundary,Bool.false_eq_true,↓reduceIte]
  · omega
  split <;> omega

theorem distinct (l : i<n) (a : r<(if y then 5 else 2)) (h : j<n)
    (b : s<(if y then 5 else 2)) (e : rank n y i r=rank n y j s) :
    i=j ∧ r=s := by
  cases y <;> simp only [rank,Bool.false_eq_true,↓reduceIte] at * <;>
    split at e <;> split at e <;> omega

theorem separate (l : i<2*n) (a : j<2*n) (e : inverse n y i=inverse n y j) : i=j := by
  cases y <;> simp only [inverse,Bool.false_eq_true,↓reduceIte] at e
  · omega
  split at e <;> split at e <;> omega

theorem rails (z : Int) (n i j r : Nat) (y : Bool) : bright z n y i r≠dark z n y j := by
  unfold bright dark site depth
  omega

theorem zeroDistinct (z : Int) (n : Nat) (y : Bool) (l : r<48) (a : s<48)
    (e : zero z n y i r=zero z n y j s) : i=j ∧ r=s := by
  unfold zero at e;omega

theorem newestX (h : 0<n) : rank n false (n-1) 1=boundary n false := by
  simp only [rank,boundary,Bool.false_eq_true,↓reduceIte];split <;> omega

theorem newestY (h : 0<n) : rank n true (n-1) 4=boundary n true := by
  simp only [rank,boundary,if_neg (show ¬(4:Nat)=0 by decide),↓reduceIte];omega

theorem fresh (l : i<n) (_a : r<5) : boundary n false<rank n true i r := by
  simp only [rank,boundary,Bool.false_eq_true,↓reduceIte];split <;> omega

theorem coldFresh (l : i<2*n) : boundary n false<inverse n true i := by
  simp only [inverse,boundary,Bool.false_eq_true,↓reduceIte];split <;> omega

/-- All but the last output use the very same eastward rays. -/
theorem routed (_l : i<n) (a : r<4) :
    rank (n*2) false (2*i+r/2) (r%2)=
      if 4*i+r+1=4*n then boundary n true+1 else rank n true i (r+1) := by
  simp only [rank,boundary,Nat.add_one_ne_zero,Bool.false_eq_true,↓reduceIte]
  split <;> split <;> omega

theorem coldRoute (n i : Nat) : inverse (n*2) false i=inverse n true (2*i+1) := by
  simp only [inverse,Bool.false_eq_true,↓reduceIte]
  split <;> omega

theorem cleared (z : Int) (b : Bool) (n i r : Nat) (y : Bool) :
    row z b (boundary n y) (zero z n y i r)=false := by
  rw [zero,east _ _ _ _ (by omega),Pulse.base,decide_eq_false]
  omega

theorem cursor (z : Int) (b : Bool) (n : Nat) (y : Bool) :
    row z b (boundary n y) (phaseAt z n y)=true := by
  rw [phaseAt,east _ _ _ _ (by omega),Pulse.base,decide_eq_true (by omega)]

end Rule30.TrackSpool.Depth
