import Rule30.WatchHeadCanalBarsScale

/-! At each new command index, retain at least one eighth of the
previously retained veto positions. Selection is independent of
the supplied flags and the grid contents. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch)
open Cable.Octet (Column choose total exchange maximal sum_le sum_const)
set_option maxRecDepth 4500

def tally (n : Nat) (f : Nat → Bool) := total (fun i => (f i).toNat) n

private theorem scaledTotal (w : Nat → Nat) (m k : Nat) :
    total (fun i => k*w i) m=k*total w m := by
  induction m with
  | zero => rw [total,total,Nat.mul_zero]
  | succ m ih => rw [total,ih,total,Nat.mul_add]

private theorem dense (g : Nat → Nat → Nat) (f : Nat → Bool) (n N : Nat) (l : 0<N)
    (h : ∀i<n,f i=true → N≤8*total (fun k => g k i) N) :
    tally n f≤8*Cable.Octet.score g n (choose g n N) := by
  have a := sum_le (fun i => N*(f i).toNat) (fun i => 8*total (fun k => g k i) N) n
    (fun i u => by
      dsimp only
      cases v : f i
      · rw [show Bool.toNat false=0 from rfl,Nat.mul_zero];exact Nat.zero_le _
      rw [show Bool.toNat true=1 from rfl,Nat.mul_one];exact h i u v)
  rw [scaledTotal,scaledTotal,←exchange] at a
  have b := sum_le (Cable.Octet.score g n) (fun _ => Cable.Octet.score g n (choose g n N)) N
    (fun i u => maximal (Cable.Octet.score g n) N i (Nat.le_of_lt u))
  rw [sum_const] at b
  apply Nat.le_of_mul_le_mul_left _ l
  rw [Nat.mul_left_comm]
  exact Nat.le_trans a (Nat.mul_le_mul_left 8 b)

variable (n b h : Nat) (f : Nat → Bool)

def rawScore (r i : Nat) := (column n b h).matchAt (Square.start n i) (stepSize n i) r
def masked (r i : Nat) := if f i then rawScore n b h r i else 0
def best := choose (masked n b h f) n (column n b h).interval
def normalize (r : Nat) :=
  if (column n b h).value (r+rank n) then r else r+(column n b h).half
def chosen := normalize n b h (best n b h f)
def atPhaseIndex (r : Nat) (w : Bits) :=
  (column n b h).value (r+(launch 0 w+age n))
def mark (r : Nat) := atPhaseIndex n b h r (intact n)
def pairHigh (r i : Nat) :=
  atPhaseIndex n b h r (defect n i false) || atPhaseIndex n b h r (defect n i true)
def retained (i : Nat) := f i && pairHigh n b h (chosen n b h f) i

theorem normal (r : Nat) : (column n b h).value (normalize n b h r+rank n)=true := by
  unfold normalize
  split
  · assumption
  rename_i g
  rw [Nat.add_right_comm,(column n b h).opposite,Bool.eq_false_iff.mpr g]
  rfl

theorem highAt : mark n b h (chosen n b h f)=true := by
  rw [mark,atPhaseIndex,Square.arrival]
  exact normal n b h _

theorem value (i : Nat) (l : i≤n) :
    masked n b h f (best n b h f) i=(retained n b h f i).toNat := by
  rw [masked,retained]
  cases e : f i
  · rfl
  rw [if_pos rfl,Bool.true_and]
  have a : rawScore n b h (best n b h f) i=rawScore n b h (chosen n b h f) i := by
    rw [chosen,normalize]
    split
    · rfl
    exact ((column n b h).inverted ..).symm
  have v : (column n b h).value (chosen n b h f+rank n)=true := normal n b h _
  rw [a,rawScore,Column.matchAt,Nat.add_assoc (chosen n b h f) (Square.start n i) (8*stepSize n i),
    sizeFits n i l,v,pairHigh,atPhaseIndex,atPhaseIndex,shifted n i false l,shifted n i true l,
    show Bool.toNat false=0 from rfl,show Bool.toNat true=1 from rfl,Nat.zero_mul,
    Nat.one_mul,Nat.add_zero,Nat.add_assoc]
  cases (column n b h).value (chosen n b h f+Square.start n i) <;>
    cases (column n b h).value (chosen n b h f+(Square.start n i+stepSize n i)) <;> decide

theorem fraction : tally n f≤8*tally n (retained n b h f) := by
  have v := dense (masked n b h f) f n (column n b h).interval
    (Nat.add_pos_left (column n b h).positive _) (by
      intro i _ e
      simp only [masked,e,if_true]
      exact (column n b h).eligible _ _)
  exact Nat.le_trans v (Nat.mul_le_mul_left _ (sum_le _ _ _
    fun i l => Nat.le_of_eq (value n b h f i (Nat.le_of_lt l))))

def mask : Nat → Nat → Bool
  | 0,_ => true
  | j+1,i => retained n b j (mask j) i

theorem common : n≤8^h*tally n (mask n b h) := by
  induction h with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,tally]
    simpa only [Nat.mul_one] using Nat.le_of_eq (sum_const n 1).symm
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (fraction n b j (mask n b j)))

theorem before {i u : Nat} (l : h<u) (a : mask n b u i=true) : mask n b (h+1) i=true := by
  induction u with
  | zero => omega
  | succ t ih =>
    by_cases e : h=t
    · rwa [e]
    rw [mask,retained,Bool.and_eq_true] at a
    exact ih (by omega) a.1

end Rule30.SparseTag.Square.Bars
