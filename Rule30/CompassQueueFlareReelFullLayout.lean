import Rule30.CompassQueueFlareReelFullSource

/-! One literal for every input symbol. On a word of even length, odd-indexed symbols occupy western slots. Every other symbol is placed east of the fixed pulse source. Placement uses width and index alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def eligible (n i : Nat) := decide (n%2=0) && decide (i%2=1)
def lane (n i : Nat) := if eligible n i then i else n+1+i
def label (i : Nat) := decide (i%2=1)
def shift (b : Bool) : Int := if b then 0 else 30
def bias (b : Bool) := 166+shift b
def port (n i : Nat) := slot n (lane n i)+shift (label i)
def flip (i : Nat) (b : Bool) := if label i then b else !b

theorem amount (b : Bool) : 0≤shift b ∧ shift b≤30 := by cases b <;> decide
def extent (n : Nat) := gap n*(2*n+1)
def lastCell (n : Nat) : Int := 26+286*↑(extent n)

def selected (v : Word) (x : Int) :=
  (List.finRange v.length).any fun i => flip i.val v[i.val] && decide (x=port v.length i.val)
def reservoir (v : Word) : Row := fun x => if selected v x then !(bare x) else bare x
def layout (v : Word) : Row := fun x => if x=edge v.length then false else reservoir v x

def code : Encoding where
  left := Spool.code.left
  right := Spool.code.right
  start _ := 26
  data v := List.ofFn fun i : Fin (1+286*extent v.length) => layout v (26+↑i.val)

variable {v : Word} {n i j t : Nat} {x : Int}

theorem selection (v : Word) (x : Int) : selected v x=true ↔
    ∃i : Fin v.length,flip i.val v[i.val]=true ∧ x=port v.length i.val := by
  simp [selected,List.finRange,List.mem_ofFn]

theorem length_field (n : Nat) : 26≤edge n ∧ edge n≤lastCell n := by
  have z := Nat.mul_le_mul_left (gap n) (by omega : n≤2*n+1)
  unfold edge width lastCell extent
  omega

theorem inside_field (h : i<n) : 26≤port n i ∧ port n i<lastCell n := by
  have l : lane n i<2*n+1 := by unfold lane;split <;> omega
  have a := spacing l n
  have := amount (label i)
  unfold port slot lastCell extent at *
  omega

theorem side (h : i<n) :
    (eligible n i=true ∧ port n i+2*↑(range n)+184≤edge n) ∨
    (eligible n i=false ∧ edge n+2*↑(range n)+388≤port n i) := by
  have b := amount (label i)
  by_cases a : eligible n i=true
  · have l : label i=true := (Bool.and_eq_true _ _).mp a |>.2
    exact .inl ⟨a,by rw [port,lane,if_pos a,l,show shift true=0 by rfl,Int.add_zero];exact margin h⟩
  have g := spacing (by omega : n<n+1+i) n
  refine .inr ⟨by simpa using a,?_⟩
  rw [port,lane,if_neg a]
  unfold edge width slot at *
  omega

theorem same_lane (h : i<n) (k : j<n) : lane n i=lane n j ↔ i=j := by
  constructor
  · intro e
    unfold lane at e
    split at e <;> split at e <;> omega
  intro e;rw [e]

theorem same_port (h : i<n) (k : j<n) : port n i=port n j ↔ i=j := by
  constructor
  · intro e
    have a := amount (label i)
    have b := amount (label j)
    unfold port at e
    rcases Nat.lt_trichotomy (lane n i) (lane n j) with l|l|l
    · have := spacing l n;omega
    · exact (same_lane h k).mp l
    have := spacing l n;omega
  intro e;rw [e]

theorem here (h : i<v.length) : selected v (port v.length i)=flip i v[i] := by
  rw [Bool.eq_iff_iff,selection]
  constructor
  · rintro ⟨j,g,p⟩
    have z := (same_port h j.isLt).mp p
    subst i;exact g
  exact fun g => ⟨⟨i,h⟩,g,rfl⟩

theorem literal (h : i<v.length) : layout v (port v.length i)=v[i] := by
  have g := side h
  rw [layout,if_neg (by omega),reservoir,here h,bare,
    same (j:=bias (label i)) (by unfold bias port slot;omega),flip]
  cases label i <;> cases v[i] <;> decide

theorem outside (v : Word) (x : Int) (l : x<26 ∨ lastCell v.length<x) : layout v x=bare x := by
  have p := length_field v.length
  rw [layout,if_neg (by omega),reservoir,if_neg]
  rw [selection]
  rintro ⟨i,_,rfl⟩
  have := inside_field i.isLt
  omega

theorem encoded (v : Word) : code.row v=layout v := by
  funext x
  rw [Encoding.row]
  dsimp only [code,Spool.code]
  split
  · rename_i e
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      outside v x (.inl e),bare]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show 26+↑(x-26).toNat=x by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [outside v x (Or.inr (by unfold lastCell;omega))]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,bare]
  exact same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
