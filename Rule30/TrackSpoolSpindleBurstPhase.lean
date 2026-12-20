import Rule30.TrackSpoolSpindleBurstRead

/-!
Additional zero input slots give a physical phase indication through
the high substitution. The first spare ordinal follows the ordinary
halving schedule. The last pilot is the next surviving lane and its
high-phase keep or drop command reports the parity of the survivor
count. Data and pilot lanes use the identical local operations.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (select)
open Ruler (frame)
set_option maxHeartbeats 4500000

def padding (n : Nat) := 2^(n-1)
def row (P : Word) (n : Nat) (w : Word) :=
  load P n (w++List.replicate (padding n+1) false)
def line (P : Word) (n c : Nat) := location P (span P n) n c
def pilot (P : Word) (n k c : Nat) := axis (line P n c) k
def phaseX (P : Word) (x : Row) (n k c : Nat) := !frame x (14*k) (pilot P n k c+7)
def phaseY (P : Word) (x : Row) (n k c : Nat) :=
  !frame x (14*k+7) (pilot P n k c-14+9)
def phaseZ (P : Word) (x : Row) (n c : Nat) :=
  !frame x (14*n+17) (pilot P n n (c+padding n)-27+7)

variable {P w : Word} {x : Row} {n k h m : Nat}

theorem mounted (P : Word) (n : Nat) (w : Word) :
    Bank P (row P n w) (span P n) n 0 w ∧
    (∀i,i≤padding n →
      Lane (row P n w) (line P n (w.length+i)) P (w.length+i) 0 n false) ∧
    ∀r,r<0 ∨ pitch P n*↑(w.length+(padding n+1))≤r → row P n w r=false := by
  obtain ⟨g,l⟩ := Burst.installed P n (w++List.replicate (padding n+1) false)
  constructor
  · intro i a c
    have p : i<w.length := by
      by_cases e : i<w.length
      · exact e
      rw [List.getElem?_eq_none (by omega)] at c
      contradiction
    exact g i a (by rw [List.getElem?_append_left p,c])
  rw [List.length_append,List.length_replicate] at l
  refine ⟨?_,l⟩
  intro i u
  have p := g (w.length+i) false (by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate])
  rwa [Nat.zero_add] at p

theorem firstLane (P : Word) (n : Nat) (w : Word) :
    Lane (row P n w) (line P n w.length) P w.length 0 n false :=
  (mounted P n w).2.1 0 (Nat.zero_le _)

theorem phases (P : Word) (u : k<n) (l : w.length=2^k*m) :
    phaseX P (row P n w) n k w.length=false ∧
    phaseY P (row P n w) n k w.length=false ∧
    phaseX P (row P n w) n (k+1) w.length=decide (m%2=1) := by
  have a := firstLane P n w
  have c := (a.run (Nat.le_of_lt u)).1.phase
  have d := (a.run u).1.phase
  have r := a.lowY u
  have p : 2^k∣w.length := ⟨m,l⟩
  rw [select,if_pos p] at r
  rw [decide_eq_false (not_not_intro p)] at c
  have g := Pass.high l
  have v : decide (¬2^(k+1)∣w.length)=decide (m%2=1) := by simp only [g]
  rw [v] at d
  have q := r 9 (by decide)
  refine ⟨c,?_,d⟩
  change (!frame (row P n w) (14*k+7) (axis (line P n w.length) k-14+↑(9:Nat)))=false
  rw [q]
  rfl

theorem spare (l : w.length=2^h*(2*m+1)) :
    w.length+padding (h+1)=2^(h+1)*(m+1) := by
  rw [padding,Nat.add_sub_cancel,l,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ,
    show (2*m+1).succ=2*(m+1) by omega]

theorem highPhases (P : Word) (l : w.length=2^h*(2*m+1)) :
    let n := h+1
    let y := row P n w
    phaseX P y n n w.length=true ∧ phaseY P y n n w.length=true ∧
      phaseZ P y n w.length=decide ((m+1)%2=0) := by
  let n := h+1
  have r : ¬2^n∣w.length := (Pass.high l).mpr (by omega)
  have g := (firstLane P n w).start
  rw [select,if_neg r] at g
  have f := (phases P (n:=n) (Nat.lt_succ_self _) l).2.2
  rw [decide_eq_true (by omega)] at f
  have a := (mounted P n w).2.1 (padding n) (Nat.le_refl _)
  have d := a.start
  have o : 2^n∣w.length+padding n := ⟨m+1,spare l⟩
  rw [select,if_pos o] at d
  have q : odd (w.length+padding n) n=decide ((m+1)%2=1) := by
    rw [odd,spare l,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [q] at d
  rw [program] at g d
  have y := (runPart (c:=none) (a:=none) g.1 g.2).1
  have z := (runPart (c:=none) (a:=some false) d.1 d.2).2.1
  have u := y 9 (by decide)
  have v := z 7 (by decide)
  rw [←Ruler.add] at u v
  refine ⟨f,?_,?_⟩
  · change (!frame (row P n w) (14*n+7) (axis (line P n w.length) n-14+↑(9:Nat)))=true
    rw [u]
    rfl
  change (!frame (row P n w) (14*n+17)
    (axis (line P n (w.length+padding n)) n-27+↑(7:Nat)))=_
  rw [v]
  by_cases e : (m+1)%2=1
  · rw [decide_eq_true e,decide_eq_false (by omega)]
    rfl
  rw [decide_eq_false e,decide_eq_true (by omega)]
  rfl

end Rule30.TrackSpool.Spindle.Burst
