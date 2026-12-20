import Rule30.TrackSpoolSource
import Rule30.TrackSpoolClock

/-! Each X pair and its two Y words are read from strictly increasing
lists of ray indices. Every padding zero has its own site. No deletion,
test for an occupied slot or reordering occurs during observation. -/
namespace Rule30.TrackSpool
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open RingScan
set_option Elab.async false

theorem suffix (w : Word) (n : Nat) : many w n ++ w=many w (n+1) := by
  induction n with
  | zero => simp [many]
  | succ n ih => rw [many,List.append_assoc,ih];rfl

theorem project (sample : Nat → Word) (n : Nat) (y : Bool)
    (h : ∀ i<n,sample i=block y) :
    (List.range n).flatMap sample=many (block y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih (fun i l => h i (by omega)),
      List.flatMap_cons,List.flatMap_nil,List.append_nil,h n (by omega),suffix]

def offsets (y : Bool) : List Nat := if y then
    [1,2,6,7,8,9,10,11,13,14,15,16,
     22,23,24,25,26,27,28,29,
     39,40,41,42,43,44,45,46,
     76,77,78,79,80,81,82,83,
     93,94,95,96,97,98,99,100,103,104,105,106]
  else [24,27,28,29,33,34,35,39,40,42,45,46,47,51,52,53]

def pitch (y : Bool) := if y then 108 else 54
def whereAt (n i : Nat) (y : Bool) (r : Nat) := pitch y*(n+i)+r
def group (x : Tape) (n : Nat) (y : Bool) (i : Nat) :=
  (offsets y).map (fun r => x (whereAt n i y r))
def tapeAt (x : Tape) (n : Nat) (y : Bool) :=
  (List.range n).flatMap (group x n y)
def read (x : Tape) (n : Nat) (y : Bool) : CTS.Config (Weave.program table) :=
  ⟨Weave.slot (x 0),tapeAt x n y⟩
def snapshot (k : Nat) (y : Bool) := read (view (2^k) y) (2^k) y

variable {n i j p q : Nat} {y : Bool}

theorem pattern (y : Bool) :
    (offsets y).Pairwise (·<·) ∧
    (∀ r∈offsets y, r<pitch y) ∧ (offsets y).map (rays y)=block y := by
  cases y <;> decide +kernel

theorem window (l : i<n) (m : p∈offsets y) : 0<whereAt n i y p ∧ whereAt n i y p<start n := by
  have a := (pattern y).2.1 p m
  unfold whereAt start
  cases y <;> simp only [pitch,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem ordered (pIn : p∈offsets y) (l : i<j ∨ (i=j ∧ p<q)) :
    whereAt n i y p<whereAt n j y q := by
  have a := (pattern y).2.1 p pIn
  unfold whereAt
  cases y <;> simp only [pitch,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem periodic (n i : Nat) (y : Bool) (p : Nat) :
    rays y (whereAt n i y p)=rays y p := by
  cases y <;> simp only [rays,whereAt,pitch,X,Y,Bool.false_eq_true,↓reduceIte]
  · rw [show (54*(n+i)+p)%6=p%6 by omega]
  rw [show (108*(n+i)+p)%6=p%6 by omega]

theorem literal (n i : Nat) (y : Bool) (l : i<n) :
    group (view n y) n y i=block y := by
  rw [group,←(pattern y).2.2]
  apply List.map_congr_left
  intro p m
  rw [measured (by omega) _ (window l m).2,periodic]

theorem configuration (k : Nat) (y : Bool) :
    snapshot k y=Code.epoch source (2*k+y.toNat) := by
  have a := Nat.two_pow_pos k
  rw [snapshot,read,tapeAt,project _ _ y (literal _ · y ·),generation,
    measured a y (show 0<start (2^k) by unfold start;omega)]
  cases y <;> rfl

theorem transition (k : Nat) :
    snapshot k true=Code.pass (snapshot k false) ∧
    snapshot (k+1) false=Code.pass (snapshot k true) := by
  simp only [configuration,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.mul_succ]
  exact ⟨rfl,rfl⟩

theorem sizes (k : Nat) (y : Bool) :
    (snapshot k y).tape.length=(if y then 48 else 16)*2^k := by
  rw [configuration,count]

end Rule30.TrackSpool
