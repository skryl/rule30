import Rule30.ForwardLoomOrchardSource

/-! Each independent argument controls one position in its own
rail. Even and odd slots are disjoint. The common reserve allows
every job, even the last one, to finish before any report. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon (Job)
open Beacon.Source (writes)

def reserve (N d : Nat) := 2*N+1+9*repeats d
def width (N d : Nat) := reserve N d+2*N
def left (N d a : Nat) := reserve N d+2*a
def right (N d b : Nat) := reserve N d+2*b+1

def merge (u v i : Nat) : Job :=
  if i=u then some true else if i=v then some false else none

def sheet (N d a b : Nat) :=
  List.ofFn fun i : Fin (width N d) => merge (left N d a) (right N d b) i.val

def slots (N d a b : Nat) := sheet N d a b ++ (tailWord d).map some

variable {N d a b i j : Nat} {v : Bool}

theorem sheetSize (N d a b : Nat) : (sheet N d a b).length=width N d := by
  simp [sheet]

theorem slotCount (N d a b : Nat) : (slots N d a b).length=2*reserve N d := by
  rw [slots,List.length_append,sheetSize,List.length_map,tailWord,List.length_cons,size,
    show (bits "011011110").length=9 from rfl]
  unfold width reserve
  omega

theorem singleton (xs : List Job) (l : i<xs.length)
    (h : ∀j<xs.length,xs[j]?=some (if j=i then some v else none)) : writes xs=[v] := by
  induction xs generalizing i with
  | nil => contradiction
  | cons s xs ih =>
    rw [List.length_cons] at l
    have q := Option.some.inj (h 0 (by simp))
    cases i with
    | zero =>
      have z : xs=List.replicate xs.length (none : Job) := by
        apply List.ext_getElem
        · simp
        intro j hj _
        have r := h (j+1) (by simpa)
        rw [List.getElem?_cons_succ,List.getElem?_eq_getElem hj,if_neg (by omega)] at r
        rw [List.getElem_replicate,Option.some.inj r]
      rw [q,if_pos rfl,z]
      have w := Beacon.erase xs.length []
      simp only [List.append_nil] at w
      change v::writes _=_
      rw [w];rfl
    | succ i =>
      rw [q,if_neg (by omega)]
      apply ih (i:=i) (by omega)
      intro j hj
      simpa using h (j+1) (by simpa)

theorem pairWrites (xs : List Job) (a : i<j) (l : j<xs.length)
    (h : ∀k<xs.length,xs[k]?=some (if k=i then some v else if k=j then some (!v) else none)) :
    writes xs=[v,!v] := by
  induction xs generalizing i j with
  | nil => contradiction
  | cons s xs ih =>
    rw [List.length_cons] at l
    have q := Option.some.inj (h 0 (by simp))
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        rw [q,if_pos rfl]
        change v::writes xs=_
        rw [singleton (i:=j) (v:= !v) xs (by omega) (fun k u => by
          simpa using h (k+1) (by simpa))]
      | succ i =>
        rw [q,if_neg (by omega),if_neg (by omega)]
        apply ih (i:=i) (j:=j) (by omega) (by omega)
        intro k u
        simpa using h (k+1) (by simpa)

theorem order (a b : Nat) (u : a<N) (v : b<N) (d : Nat) :
    writes (sheet N d a b)=[decide (a≤b), !(decide (a≤b))] := by
  have m : left N d a < width N d := by unfold left width;omega
  have n : right N d b < width N d := by unfold right width;omega
  by_cases g : a≤b
  · rw [decide_eq_true g]
    apply pairWrites (i:=left N d a) (j:=right N d b) _
      (by unfold left right;omega) (by rw [sheetSize];exact n)
    intro k l
    rw [List.getElem?_eq_getElem l]
    simp [sheet,merge]
  rw [decide_eq_false g]
  have h : right N d b < left N d a := by unfold left right;omega
  apply pairWrites (i:=right N d b) (j:=left N d a) _ h (by rw [sheetSize];exact m)
  intro k l
  rw [List.getElem?_eq_getElem l]
  simp [sheet,merge]
  split <;> split <;> first | rfl | omega

theorem tapeOrder (u : a<N) (v : b<N) (d : Nat) :
    writes (slots N d a b)=emitted (decide (a≤b)) d := by
  rw [slots,writes,List.filterMap_append]
  change writes (sheet N d a b)++writes ((tailWord d).map some)=_
  rw [Beacon.keeps,order a b u v];rfl

end Rule30.ForwardLoom.Orchard
