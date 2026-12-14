import Rule30.Quad.GliderDelayStack
import Rule30.Cascade

/-! The five marker bits precede a blank right background. All bits
at negative sites are free receiver data. -/
namespace Rule30.Quad.Glider.Delay
open Packet Ruler

def feed : List Bool → Int → Bool
  | [],j => if j<5 then (23:Nat).testBit j.toNat else false
  | b::w,j => if j<2524 then (word b).testBit j.toNat else feed w (j-2524)

def start (w : List Bool) (u : Row) : Row := fun j =>
  if j<0 then u j else feed w j

def extent (n : Nat) := 2524*n+5

theorem fed {x : Row} {j : Int} {w : List Bool} (h : ∀ i≥j,x i=feed w (i-j)) :
    Stack x j w := by
  induction w generalizing j with
  | nil =>
    intro i hi
    rw [h _ (by omega),feed,if_pos (by omega),show (j+↑i-j).toNat=i by omega]
  | cons b w ih =>
    constructor
    · intro i hi
      rw [h _ (by omega),feed,if_pos (by omega),show (j+↑i-j).toNat=i by omega]
    apply ih
    intro i hi
    rw [h _ (by omega),feed,if_neg (by omega),show i-j-2524=i-(j+2524) by omega]

theorem loaded (w : List Bool) (u : Row) : Stack (start w u) 0 w := by
  apply fed
  intro i hi
  simp only [start,if_neg (by omega : ¬i<0),Int.sub_zero]

theorem right (w : List Bool) (u : Row) (j : Int) (hi : ↑(extent w.length)≤j) :
    start w u j=false := by
  have blank (w : List Bool) (i : Int) (h : ↑(extent w.length)≤i) : feed w i=false := by
    unfold extent at h
    induction w generalizing i with
    | nil =>
      rw [feed,if_neg (by simp only [List.length_nil] at h;omega)]
    | cons b w ih =>
      rw [List.length_cons] at h
      rw [feed,if_neg (by omega)]
      exact ih _ (by omega)
  rw [start,if_neg (by omega)]
  exact blank _ _ hi

theorem initial (w : List Bool) (u : Row) (i : Nat) (h : i<w.length) :
    start w u (2524*↑i+758)=w[i] := by
  rw [start,if_neg (by omega)]
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    rw [List.length_cons] at h
    cases i with
    | zero =>
      simpa [feed] using literal b
    | succ i =>
      rw [feed,if_neg (by omega),show (2524:Int)*↑(i+1:Nat)+758-2524=2524*↑i+758 by omega,
        List.getElem_cons_succ]
      exact ih _ (by omega)

def arrive (w : List Bool) (u : Row) := frame (start w u) (elapsed w)

theorem marker (w : List Bool) (u : Row) : Has (arrive w u) 0 5 23 :=
  (loaded w u).wave.2

theorem source (w : List Bool) (u : Row) : arrive w u 0=true := by
  have a := marker w u 0 (by decide)
  exact a.symm

/-- The pulse is detectable by its first difference from the known
periodic pair. No count is needed to time this observation. -/
theorem first (w : List Bool) (u : Row) :
    Quiet (start w u) 0 13 (elapsed w) ∧
      arrive w u 0≠(rail (13+elapsed w)).testBit 0 := by
  refine ⟨(loaded w u).wave.1,?_⟩
  rw [source,show rail (13+elapsed w)=rail 13 by unfold rail elapsed;congr 2;omega]
  decide +kernel

def period (n i : Nat) := 2^(extent n+i)

/-- The same arithmetic signal and all intervening records play
again. At least i cells of the receiving end also return. -/
theorem repeats (w : List Bool) (u : Row) (i m t : Nat) (j : Int) (hj : -(i:Int)≤j) :
    frame (start w u) (t+period w.length i*m) j=frame (start w u) t j := by
  let off := (extent w.length:Int)-1
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih =>
    have v := Cascade.prefix_period (start w u) off (fun k hk => right _ _ _ (by unfold off at hk;omega))
      (extent w.length+i) (t+period w.length i*m) (off-j) (by unfold off;omega)
    rw [Nat.mul_succ,←Nat.add_assoc,←ih]
    simpa only [frame,Cascade.frame,period,show ∀ r : Nat,off+↑r-(off-j)=j+↑r by intro;omega] using v

end Rule30.Quad.Glider.Delay
