import Rule30.Quad.HiddenLoad
import Rule30.WatchHeadBoundary

/-!
The release controls a distant write. A mask and a second target lie
just beyond the first target. At contact the first target changes by
XOR with the gate. One tick later that physical result controls a
masked write on the second target. Both targets are programmable.
-/
namespace Rule30.Quad.Hidden
open Ruler (frame origin add front)

variable {x : Row} {j : Int} {t : Nat}

private theorem tick (y : Row) (s : Nat) (i : Int) :
    frame y (s+1) i=(frame y s i ^^ (frame y s (i+1) || frame y s (i+2))) := by
  simp only [frame,run,step,localRule]
  congr 2 <;> first | omega | (congr 1 <;> omega)

def Gap (x : Row) (j : Int) : Prop := ∀ k, j<k → k<0 → x k=false

theorem Gap.before (h : Gap x j) {s : Nat} {k : Int}
    (lo : j≤k) (hi : k+2*↑s<0) : frame x s k=x k := by
  by_cases e : s=0
  · rw [e,origin]
  rw [frame,HeadBoundary.clear (by omega) (fun i a b => h i (by omega) (by omega)),
    h _ (by omega) hi]
  simp

theorem Gap.send (h : Gap x j) (pos : 0<t) (dist : j+2*↑t=0) :
    frame x t j=(x j ^^ x 0) := by
  rw [frame,HeadBoundary.clear pos (fun i a b => h i a (by omega)),dist]

theorem Gap.neighbor (h : Gap x j) (one : x 1=true) (pos : 0<t) (dist : j+2*↑t=0) :
    frame x t (j+1)=true := by
  induction t generalizing j with
  | zero => omega
  | succ s ih =>
    rw [tick,h.before (by omega) (by omega),h _ (by omega) (by omega)]
    by_cases a : s=0
    · rw [a,origin,show j+1+2=1 by omega,one]
      simp
    have g : Gap x (j+2) := fun k lo hi => h k (by omega) hi
    rw [show j+1+2=j+2+1 by omega,ih g (by omega) (by omega)]
    simp

theorem Gap.payload (h : Gap x j) (dist : j+2*↑t=0) (s : Nat) (le : s≤t) :
    frame x s (j-1)=(x (j-1) ^^ (decide (s%2=1) && x j)) ∧
    frame x s (j-2)=(x (j-2) ^^ (decide (s%2=1) && (x (j-1) || x j))) := by
  induction s with
  | zero => simp [origin]
  | succ s ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [tick,tick,show j-1+1=j by omega,show j-1+2=j+1 by omega,
      show j-2+1=j-1 by omega,show j-2+2=j by omega,a,b,
      h.before (k:=j) (by omega) (by omega),h.before (k:=j+1) (by omega) (by omega),
      h (j+1) (by omega) (by omega)]
    have e : decide ((s+1)%2=1)=(!decide (s%2=1)) := by
      by_cases z : s%2=0
      · simp [z,show (s+1)%2=1 by omega]
      simp [show s%2=1 by omega,show (s+1)%2=0 by omega]
    rw [e]
    cases decide (s%2=1) <;> cases x j <;> cases x (j-1) <;> cases x (j-2) <;> decide

structure Outcome (x : Row) (j : Int) (t : Nat) (q b a c : Bool) : Prop where
  right : frame x t (j+1)=true
  first : frame x t j=(b ^^ q)
  mask : frame x t (j-1)=a
  second : frame x t (j-2)=c
  again : frame x (t+1) j=(!(b ^^ q))
  use : frame x (t+1) (j-2)=(c ^^ (a || (b ^^ q)))
  compare : frame x (t+2) (j-2)=(c ^^ (a == (b ^^ q)))

theorem Gap.operation (h : Gap x j) (one : x 1=true) (pos : 0<t)
    (dist : j+2*↑t=0) (even : t%2=0) :
    Outcome x j t (x 0) (x j) (x (j-1)) (x (j-2)) := by
  have right := h.neighbor one pos dist
  have first := h.send pos dist
  have pair := h.payload dist t (Nat.le_refl _)
  simp [even] at pair
  have again : frame x (t+1) j=(!(x j ^^ x 0)) := by
    rw [tick,first,right]
    simp
  have use : frame x (t+1) (j-2)=(x (j-2) ^^ (x (j-1) || (x j ^^ x 0))) := by
    rw [tick,pair.2,show j-2+1=j-1 by omega,show j-2+2=j by omega,pair.1,first]
  refine ⟨right,first,pair.1,pair.2,again,use,?_⟩
  rw [tick,use,show j-2+1=j-1 by omega,show j-2+2=j by omega,again,
    tick,pair.1,show j-1+1=j by omega,show j-1+2=j+1 by omega,right]
  simp only [Bool.or_true,Bool.xor_true]
  cases x (j-2) <;> cases x (j-1) <;> cases x j <;> cases x 0 <;> decide

/-- Choose a raw bit at time zero to give value b on the same ray
at release. All modifications here concern only the initial encoding. -/
def place (x : Row) (j : Int) (b : Bool) : Row := fun k =>
  if k=j then (x j ^^ frame x 322 j ^^ b) else x k

theorem placeRight (x : Row) (j : Int) (b : Bool) (k : Int) (h : j<k) :
    frame (place x j b) 322 k=frame x 322 k :=
  Ruler.same (a:=j+1) (fun _ e => if_neg (by omega)) _ _ (by omega)

theorem place_ok (x : Row) (j : Int) (b : Bool) : frame (place x j b) 322 j=b := by
  by_cases p : frame x 322 j=b
  · have eq : place x j b=x := by
      funext k
      rw [place,p]
      by_cases hj : k=j
      · rw [if_pos hj,hj]
        cases b <;> simp
      rw [if_neg hj]
    rw [eq,p]
  have diff : Rightmost (place x j b) x j := by
    constructor
    · rw [place,if_pos rfl]
      revert p
      cases x j <;> cases frame x 322 j <;> cases b <;> decide
    exact fun k hk => if_neg (by omega)
  have ne := (front diff 322).1
  exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ ne p

def prepareThree (j : Int) (b a c : Bool) : Row :=
  place (place (place (seed blank false) j b) (j-1) a) (j-2) c

def program (m : Row) (u : Bool) (j : Int) (b a c : Bool) : Row := fun k =>
  if k<0 then prepareThree j b a c k else source m u k

/-- The same three raw cells work for every enable and every stored
word. None of the preparation on the left depends on them. -/
theorem common (m q : Row) (u v : Bool) (j : Int) (b a c : Bool) (i : Int) (h : i<0) :
    program m u j b a c i=program q v j b a c i := by
  rw [program,program,if_pos h,if_pos h]

theorem outside (m : Row) (u : Bool) (j : Int) (b a c : Bool)
    (i : Int) (h : i<j-2 ∨ j<i) : program m u j b a c i=seed m u i := by
  by_cases hi : i<0
  · rw [program,if_pos hi,prepareThree,place,if_neg (by omega),place,
      if_neg (by omega),place,if_neg (by omega),seed,seed,if_pos hi,if_pos hi]
  rw [program,seed,if_neg hi,if_neg hi]

theorem program_ok (m : Row) (u : Bool) (j : Int) (hj : j<0) (b a c : Bool) :
    let r := frame (program m u j b a c) 322
    r j=b ∧ r (j-1)=a ∧ r (j-2)=c := by
  have p : High (program m u j b a c) m u := fun _ hi => if_neg (by omega)
  have n : High (prepareThree j b a c) blank false := by
    intro i hi
    rw [prepareThree,place,if_neg (by omega),place,if_neg (by omega),
      place,if_neg (by omega),high _ _ _ hi]
  have same := protect p n (fun _ h => if_pos h) (Nat.le_refl 322)
  dsimp only
  rw [same _ hj,same _ (by omega),same _ (by omega),prepareThree,placeRight _ _ _ _ (by omega),
    placeRight _ _ _ _ (by omega),place_ok,placeRight _ _ _ _ (by omega),place_ok,place_ok]
  exact ⟨rfl,rfl,rfl⟩

variable {m : Row} {u : Bool}

theorem Aligned.cross (h : Aligned x m u j) (pos : 0<t) (dist : j+2*↑t=0) :
    frame x (322+t) j=(x j ^^ prepare j ^^ (u && m 0)) := by
  have g : Gap (frame x 322) j := fun k lo hi => (h.same 322 k lo).trans (clear _ _ _ hi)
  rw [add,g.send pos dist,h.load (by omega),(h.high (by omega)).release.1]

/-- One orbit reuses the two targets and the controller indefinitely.
The interval is a sufficient period of the relevant suffix. -/
theorem recurring (m : Row) (u : Bool) (b a c : Bool) (pos : 0<t)
    (even : t%2=0) (n : Nat) :
    let j : Int := -2*↑t
    let y := frame (program m u j b a c) (322+span (2*t+2)*n)
    Outcome y j t (u && m 0) b a c := by
  let i : Int := -2*↑t
  let z := program m u i b a c
  let w := frame z (322+span (2*t+2)*n)
  have xt : Aligned z m u i := fun k h => outside _ _ _ _ _ _ _ (.inr h)
  have high := xt.high (by unfold i;omega)
  have eq (k : Int) (hk : i-2≤k) : w k=frame z 322 k :=
    high.periodic _ _ _ _ (by unfold i at hk;omega)
  have gap : Gap w i := by
    intro k lo hi
    rw [eq _ (by omega),xt.same _ _ lo,clear _ _ k hi]
  have one : w 1=true := (eq _ (by unfold i;omega)).trans high.release.2.1
  have r := gap.operation one pos (by unfold i;omega) even
  have p : frame z 322 i=b ∧ frame z 322 (i-1)=a ∧ frame z 322 (i-2)=c :=
    program_ok _ _ _ (by unfold i;omega) _ _ _
  rw [eq 0 (by unfold i;omega),high.release.1,eq i (by omega),p.1,
    eq (i-1) (by omega),p.2.1,eq (i-2) (by omega),p.2.2] at r
  exact r

end Rule30.Quad.Hidden
