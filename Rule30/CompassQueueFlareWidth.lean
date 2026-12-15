import Rule30.CompassQueueFlareRim

/-! The moving boundaries of the prefix record the exact number of
remaining zeros. Their locations and the last sixteen cells recover
the source state without a supplied command index or opening time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Prefix
open Center.Reverse (word short)
open Fast (Top)
open Back (ahead)
open Watched.Control.Motion.Vault (Ray.walk)

def End (x : Row) (r : Int) := x r=true ∧ ∀ i>r,x i=false

theorem End.unique {x : Row} {r s : Int} (h : End x r) (g : End x s) : r=s := by
  rcases Int.lt_trichotomy r s with a|a|a
  · exact False.elim (Bool.false_ne_true ((h.2 _ a).symm.trans g.1))
  · exact a
  exact False.elim (Bool.false_ne_true ((g.2 _ a).symm.trans h.1))

private theorem tail {x : Row} {r : Int} (h : ∀ i>r,x i=false) (t : Nat) :
    run x t (r+↑t)=x r ∧ ∀ i>r+↑t,run x t i=false := by
  induction t with
  | zero => simpa [run] using And.intro (rfl : x r=x r) h
  | succ t ih =>
    constructor
    · rw [run,Rule30.step,show r+↑(t+1:Nat)-1=r+↑t by omega,ih.1,ih.2 _ (by omega),
        ih.2 _ (by omega)]
      simp [localRule]
    intro i hi
    rw [run,Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem marker (t : Nat) (v : Bool) {u : Nat} (b : u≤t) :
    End (run (row t [v]) u) (ahead t+33-↑(t-u:Nat)) := by
  let r := ahead t+34-↑t
  have g : ∀ i>r,row t [v] i=false := (Back.earlier (Copy.blank (8*t) [v]) t).2
  have z : row t [v] r=false := by
    rw [←(tail g t).1,endPoint]
    exact Copy.blank _ _ _ (by unfold r ahead;omega)
  have s : ∀ i>r-1,row t [v] i=false := by
    intro i hi
    by_cases e : i=r
    · rw [e,z]
    exact g _ (by omega)
  have a : row t [v] (r-1)=true := by
    rw [←(tail s t).1,endPoint,show r-1+↑t=site (8*t)+18+↑(15:Nat) by unfold r ahead;omega,
      Copy.retained _ _ 15]
    cases v <;> decide +kernel
  rw [show ahead t+33-↑(t-u:Nat)=r-1+↑u by unfold r;omega]
  exact ⟨(tail s u).1.trans a,(tail s u).2⟩

theorem End.top {x : Row} {r : Int} (h : End x r) :
    Top x (r-15) (word x (r-15) 16) := by
  intro i
  by_cases g : i<16
  · rw [Center.word_bit _ _ g]
  rw [h.2 _ (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))]

def gap (k : Nat) := 27+Rim.offset k-↑k

theorem grows (k : Nat) : gap k<gap (k+1) := by
  unfold gap Rim.offset
  repeat' first | split | omega

theorem longer {j k : Nat} (h : j<k) : gap j<gap k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases p : j=k
    · rw [p];exact grows k
    exact Int.lt_trans (ih (by omega)) (grows k)

theorem sameGap {j k : Nat} (e : gap j=gap k) : j=k := by
  rcases Nat.lt_trichotomy j k with z|z|z
  · have := longer z;omega
  · exact z
  have := longer z;omega

/-- A passive reader. The rightmost marker and the first departure
from the wall may be arbitrarily far apart. -/
def reads (x : Row) (i k : Nat) (b : Bool) :=
  ∃ l r, Rim.Boundary x l ∧ End x r ∧ r-l=gap k ∧
    r=42+104*↑(i+k:Nat)-↑k ∧ (Ray.walk (word x (r-15) 16) k).testBit 0=(!b)

theorem decoded (t : Nat) (v : Bool) {u : Nat} (h : u≤t) (i k : Nat) (b : Bool) :
    reads (run (code.row (tape t v)) u) i k b ↔ i=u ∧ k=t-u ∧ b=v := by
  rw [placed]
  let x := run (row t [v]) u
  let l := ahead t+6-Rim.offset (t-u)
  let r := ahead t+33-↑(t-u:Nat)
  have left : Rim.Boundary x l := Rim.boundary (boundary t v h)
  have right : End x r := marker t v h
  have width : r-l=gap (t-u) := by unfold r l;rw [gap];omega
  have loc : r=42+104*↑(u+(t-u):Nat)-↑(t-u:Nat) := by rw [Nat.add_sub_of_le h];unfold r ahead site;omega
  have bit : (Ray.walk (word x (r-15) 16) (t-u)).testBit 0=(!v) := by
    rw [←right.top.run _ 0,Ruler.frame]
    unfold x
    rw [←run_add,Nat.add_sub_of_le h,endPoint,
      show r-15+↑(0:Nat)+↑(t-u:Nat)=site (8*t)+18+↑(0:Nat) by unfold r ahead;omega,
      Copy.retained _ _ 0]
    cases v <;> decide +kernel
  constructor
  · rintro ⟨a,c,p,q,z,s,w⟩
    rw [Rim.unique p left,End.unique q right,width] at z
    have m := sameGap z
    rw [End.unique q right,←m] at s w
    have g : i=u := by omega
    rw [bit] at w
    exact ⟨g,m.symm,Bool.not_inj w.symm⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨l,r,left,right,width,loc,bit⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Prefix
