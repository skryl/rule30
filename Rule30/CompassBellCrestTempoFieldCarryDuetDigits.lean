import Rule30.CompassBellCrestTempoFieldCarryDuetJoint
import Rule30.SparseTagLinear

/-! Serialize the two populations independently. Each field contributes one pair
per binary place, from low to high. An empty field contributes no pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


abbrev Pairs := List (Bool × Bool)
def get (w : Pairs) (i : Nat) := w[i]?.getD (false,false)
def west (w : Pairs) : Menu := fun i => (get w i).1
def east (w : Pairs) : Menu := fun i => (get w i).2
def equal (w : Pairs) := ∀z∈w,z.1=z.2

def width (n : Nat) := min n (n.log2+1)
def digits (x : Word) : Pairs :=
  (List.range (width x.length)).map fun i =>
    ((x.count true).testBit i,(x.count false).testBit i)

def serial (xs : List Word) : Pairs := xs.flatMap digits
def data (w : Word) := serial (SparseTag.questions w)

theorem wide (n i : Nat) (p : width n≤i) : n<2^i := by
  unfold width at p
  have a : n<2^(width n) := by
    rw [width,Nat.min_def]
    split
    · exact Nat.lt_two_pow_self
    exact Nat.lt_log2_self
  exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) p)

theorem digitsIff (x : Word) : equal (digits x) ↔ SparseTag.value x=0 := by
  have c : SparseTag.value x=0 ↔ x.count true=x.count false := by
    unfold SparseTag.value
    omega
  simp only [equal,digits,List.forall_mem_map,List.mem_range,c]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases p : i<width x.length
    · exact h _ p
    have a := wide _ _ (Nat.le_of_not_gt p)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt List.count_le_length a),
      Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt List.count_le_length a)]
  intro h i _
  rw [h]

theorem tracks (w : Pairs) : west w=east w ↔ equal w := by
  constructor
  · intro h z p
    obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp p
    simpa [west,east,get,g] using congrFun h i
  intro h
  funext i
  rw [west,east,get]
  cases g : w[i]? with
  | none => rfl
  | some z => exact h z (List.mem_iff_getElem?.mpr ⟨_,g⟩)

theorem serialIff (xs : List Word) : equal (serial xs) ↔ SparseTag.balanced xs := by
  constructor
  · intro h x l
    exact (digitsIff x).mp (fun z p => h _ (List.mem_flatMap.mpr ⟨x,l,p⟩))
  intro g z h
  obtain ⟨x,p,q⟩ := List.mem_flatMap.mp h
  exact (digitsIff x).mpr (g x p) z q

theorem meaning (w : Word) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔ west (data w)≠east (data w) := by
  rw [SparseTag.answer,SparseTag.data,SparseTag.any,Ne,tracks,data,serialIff]

theorem bound (xs : List Word) : (serial xs).length≤xs.flatten.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [show serial (x::xs)=digits x++serial xs from rfl,List.length_append,digits,
      List.length_map,List.length_range,List.flatten_cons,List.length_append]
    exact Nat.add_le_add (Nat.min_le_left ..) ih

theorem size (w : Word) : (data w).length≤4*w.length+1 :=
  Nat.le_trans (bound _) (SparseTag.Linear.total _)

theorem below (w : Pairs) {i : Nat} (d : west w i≠east w i) : i<w.length := by
  by_cases l : i<w.length
  · exact l
  apply False.elim
  apply d
  rw [west,east,get,List.getElem?_eq_none (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
