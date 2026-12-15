import Rule30.CompassBellApertureSevenRounds
import Rule30.CompassBellApertureSevenStripe

/-!
The marked token is emitted only by an unvetoed request at time
six modulo seven. Sixteen new digits extend the represented region
by one entire spatial period on the right.
-/
namespace Rule30.Watched.Control.Seven.Edge
open Scan

def phase (d : Nat) : Time := ⟨d%7,by omega⟩

theorem later (d : Nat) : phase (d+1)=phase d+1 := by
  apply Fin.ext
  change (d+1)%7=(d%7+1)%7
  omega

def signal (t : Time) (_ b c : Digit) := decide (t=6) && tag b && !bit b && !bit c
def fill (t : Time) (i : Nat) := binary (wall (t.val+1) i) false
def model : Scheme := ⟨signal,16,fill,fun t => decide (t≠0)⟩
abbrev reader := scanner model

def extent (w : List Bool) (d : Nat) := width w+15+16*d
def scale (w : List Bool) (d : Nat) := (extent w 0).log2+1+d

theorem grows (w : List Bool) (d : Nat) : extent w (d+1)=extent w d+16 := by
  unfold extent;omega

theorem enough (w : List Bool) (d : Nat) : extent w d≤2^scale w d := by
  induction d with
  | zero => exact Nat.le_of_lt Nat.lt_log2_self
  | succ d ih =>
    rw [grows,show scale w (d+1)=scale w d+1 by rfl,Nat.pow_succ]
    unfold extent width at *
    omega

structure MatchLine (d : Nat) (y : Row) (s : Line) : Prop where
  data : ∀ i : Nat,bit (s (d+i))=y (1+↑i)
  marks : ∀ i : Nat,tag (s i)=decide (i=d)

variable {d : Nat} {y : Row} {s : Line}

theorem MatchLine.shift (h : MatchLine d y s) (l : Live d y) :
    MatchLine (d+1) (step y) (produce (phase d) s) := by
  constructor
  · intro i
    have a : bit (lag s 1 (d+1+i))=y (1+↑i) := by
      rw [lag,if_pos (by omega),show d+1+i-1=d+i by omega,h.data]
    have b : bit (s (d+1+i))=y (1+↑i+1) := by
      rw [show d+1+i=d+(i+1) by omega,h.data,show (1+↑(i+1:Nat):Int)=1+↑i+1 by omega]
    rw [produce,cell,(Scan.read _ _).1,a,b,step]
    congr 1
    cases i with
    | zero =>
      have r : tag (lag s 2 (d+1))=false := by
        rw [lag]
        split
        · rw [h.marks,decide_eq_false (by omega)]
        rfl
      rw [Nat.add_zero,r,lag,if_pos (by omega : 1≤d+1),Nat.add_sub_cancel,h.marks,h.marks]
      simp [show (1+↑(0:Nat)-1:Int)=0 by decide,centerBit l,clock,phase,Fin.ext_iff]
    | succ j =>
      rw [lag,if_pos (by omega : 1≤d+1+(j+1)),h.marks,decide_eq_false (by omega : ¬d+1+(j+1)-1=d)]
      rw [Bool.false_and,if_neg (by decide : ¬false=true)]
      rw [lag,if_pos (by omega),show d+1+(j+1)-2=d+j by omega,h.data]
      congr 1;omega
  intro i
  rw [produce,cell,(Scan.read _ _).2,lag]
  split
  · rw [h.marks];apply Bool.eq_iff_iff.mpr;simp;omega
  rw [decide_eq_false (by omega)]
  rfl

theorem MatchLine.test (h : MatchLine d y s) (i : Nat) :
    probe model (phase d) s i=true ↔ i=d+1 ∧ permit d y=true := by
  have a : tag (lag s 1 i)=decide (i=d+1) := by
    rw [lag]
    split
    · rw [h.marks];apply Bool.eq_iff_iff.mpr;simp;omega
    rw [decide_eq_false (by omega)];rfl
  have b : phase d=6 ↔ d%7=6 := Fin.ext_iff
  change signal (phase d) (lag s 2 i) (lag s 1 i) (s i)=true ↔ _
  rw [signal,a]
  by_cases e : i=d+1
  · subst i
    rw [lag,if_pos (by omega),Nat.add_sub_cancel,←Nat.add_zero d,h.data]
    simp [permit,wants,blocks,h.data,b]
  simp [e]

theorem MatchLine.tail {w : List Bool}
    (h : MatchLine (d+1) (run (Edge.seed w) (d+1)) s) :
    ∀ i<16,s (extent w d+i)=fill (phase d) i := by
  intro i _
  have b := fits w
  let j := extent w d+i-(d+1)
  have a : extent w d+i=d+1+j := by unfold j extent;omega
  have u := h.data j
  have z := h.marks (d+1+j)
  have ge : w.length+1+(d+1)<1+j := by unfold j extent;omega
  rw [decide_eq_false (by omega : ¬d+1+j=d+1)] at z
  rw [clear _ _ _ (by omega),wall] at u
  have r : (1+(j:Int))%15=i%15 := by unfold j extent width;omega
  rw [r] at u
  rw [a,show s (d+1+j)=binary (bit (s (d+1+j))) (tag (s (d+1+j))) by
    exact (show ∀ x : Digit, x=binary (bit x) (tag x) by decide) _,z,u,fill,wall,
    show ((phase d).val+1)%7=(d+1)%7 by unfold phase;dsimp;omega]

end Rule30.Watched.Control.Seven.Edge
