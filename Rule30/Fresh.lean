import Rule30.RotatingDriver
import Rule30.Diagonal
import Rule30.Cascade

/-!
Follow the first change at a physical moving coordinate relative to
the uncut 19-bit background. The odd rotation and the dyadic period
behind the blank front force a first change at every deeper coordinate.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal

def Stock (x : Row) (a : Int) := ∀ j<a, x j=ground j

theorem blank : Blank start := fun _ h => if_neg (by omega)
theorem stock : Stock start 0 := fun _ h => if_pos h

variable {x y : Row} {a j : Int} {t d : Nat}

theorem Stock.until (e : Stock x a) (far : j+2*t<a) :
    frame x t j = frame ground t j := light_cone (fun k _ b => e k (by omega))

theorem repeats (b : Blank x) (d : Nat) (deep : -j<d) (t k : Nat) :
    frame x (t+2^d*k) j=frame x t j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have q := Cascade.prefix_period x 0 b d (t+2^d*k) (-j) deep
    simp only [Cascade.frame,Int.zero_add,Int.sub_neg,Int.add_comm _ j] at q
    exact q.trans ih

private theorem cover (d : Nat) (r : Int) :
    ∃ k : Nat, k<19 ∧ (↑(2^d*k:Nat) : Int)%19=r%19 := by
  induction d generalizing r with
  | zero => exact ⟨(r%19).toNat,by omega,by simp;omega⟩
  | succ d ih =>
    obtain ⟨k,h,e⟩ := ih (10*r)
    refine ⟨k,h,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

/-- Even a coordinate initially copied from arbitrarily deep in the
background must differ from its background at some later tick. -/
theorem separates (b : Blank x) (d : Nat) (deep : -j<d) :
    ∃ n≤2^d*(195*18), frame x n j≠frame ground n j := by
  let goal : Int := if x j then 5 else 6
  obtain ⟨k,h,e⟩ := cover d (14*(goal-j))
  refine ⟨2^d*(195*k),Nat.mul_le_mul_left _ (by omega),?_⟩
  have q := repeats b d deep 0 (195*k)
  rw [Nat.zero_add,origin] at q
  rw [q,show 2^d*(195*k)=195*(2^d*k) by rw [← Nat.mul_assoc,Nat.mul_comm (2^d),Nat.mul_assoc],
      shifts,ground,pattern,show (j+15*↑(2^d*k:Nat))%19=goal%19 by omega]
  unfold goal
  cases x j <;> decide

structure First (x : Row) (j : Int) (t : Nat) : Prop where
  prior : ∀ n<t, frame x n j=frame ground n j
  changed : frame x t j≠frame ground t j

def time (x : Row) (j : Int) :=
  Odometer.first (fun t => frame x t j ^^ frame ground t j) (2^((-j).toNat+1)*(195*18))

theorem first (b : Blank x) (j : Int) : First x j (time x j) := by
  let d := (-j).toNat+1
  let f (n : Nat) := frame x n j ^^ frame ground n j
  obtain ⟨_,h,r⟩ := Odometer.first_spec f (2^d*(195*18))
  have u (n : Nat) (lt : n<time x j) : frame x n j=frame ground n j := by
    simpa [f,Odometer.blank] using h n lt
  refine ⟨u,?_⟩
  intro z
  have w : time x j=2^d*(195*18) := r (show f (time x j)=false by simp [f,z])
  obtain ⟨n,le,ne⟩ := separates b d (j:=j) (by unfold d;omega)
  by_cases l : n<time x j
  · exact ne (u _ l)
  rw [show n=time x j by omega] at ne
  exact ne z

theorem First.lower (h : First x j t) (e : Stock x a) : a≤j+2*t := by
  apply Classical.byContradiction;intro lt
  exact h.changed (e.until (by omega))

def input (x : Row) (j : Int) := x (j+1) || x (j+2)

def reset (x y : Row) (j : Int) : Row :=
  fun k => if k=j+1 ∨ k=j+2 then y k else x k

/-- In the unmodified spacetime the first write is entirely due to
the two sites on the right. Putting just those two cells back to
stock on the preceding row suppresses the write. -/
theorem First.cause (h : First x j (t+1)) :
    let q := frame x t
    let r := frame ground t
    q j=r j ∧ input q j≠input r j ∧
    frame (reset q r j) 1 j=frame ground (t+1) j := by
  have atTick := h.prior t (by omega)
  have z := h.changed
  rw [add,add,tick,tick,atTick] at z
  dsimp only
  refine ⟨atTick,fun e => z (congrArg (fun k => frame ground t j ^^ k) e),?_⟩
  rw [add ground,tick,tick]
  simp [reset,if_pos (show j+1=j+1 ∨ j+1=j+2 by omega),
    if_pos (show j+2=j+1 ∨ j+2=j+2 by omega),if_neg (show ¬(j=j+1 ∨ j=j+2) by omega),atTick]

theorem First.incoming (h : First x j (t+1)) (b : Blank x) :
    time x (j+1)≤t ∨ time x (j+2)≤t := by
  apply Classical.byContradiction;intro bad
  apply h.cause.2.1
  rw [input,input,(first b (j+1)).prior t (by omega),(first b (j+2)).prior t (by omega)]

end Rule30.Rotor.Fresh
