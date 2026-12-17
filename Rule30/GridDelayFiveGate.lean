import Rule30.GridDelayFiveLevel

/-!
The carry cell has usable neighbors. Its current value toggles the
nearest one. Two ticks later both operands restore, and the next
cell has been toggled by a controlled equality test. A blank gap
of length 4n buys n repetitions for either source value.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

def enabled (d p q : Bool) := d && !(p ^^ q)

def operation (x : Row) (i : Int) :=
  let d := x i
  let p := x (i-1)
  let q := x (i-2)
  let z := x (i-3)
  frame x 1 (i-1)=(p ^^ d) ∧ frame x 1 (i-2)=(q ^^ (p || d)) ∧
  frame x 2 (i-1)=p ∧ frame x 2 (i-2)=q ∧
  frame x 2 (i-3)=(z ^^ enabled d p q)

theorem local_op (x : Row) (i : Int) (a : x (i+1)=false) (b : x (i+2)=false)
    (c : x (i+3)=false) : operation x i := by
  have p : ∀ d p q z : Bool,
      let u := localRule p d false
      let v := localRule q p d
      let w := localRule z q p
      let d' := localRule d false false
      u=(p ^^ d) ∧ v=(q ^^ (p || d)) ∧
      localRule u d' (localRule false false false)=p ∧
      localRule v u d'=q ∧ localRule w v u=(z ^^ enabled d p q) := by decide
  dsimp only [operation]
  have t (r : Int) : frame x 2 r=localRule (frame x 1 r)
      (frame x 1 (r+1)) (frame x 1 (r+2)) := HiddenTile.advance x 1 r
  have u (r : Int) : frame x 1 r=localRule (x r) (x (r+1)) (x (r+2)) := by
    simpa only [Ruler.origin] using HiddenTile.advance x 0 r
  simp only [t,u,show i-3+1=i-2 by omega,
    show i-3+2=i-1 by omega,show i-2+1=i-1 by omega,show i-2+2=i by omega,
    show i-1+1=i by omega,show i-1+2=i+1 by omega,show i+1+1=i+2 by omega,
    show i+1+2=i+3 by omega,a,b,c]
  exact p (x i) (x (i-1)) (x (i-2)) (x (i-3))

theorem quiet {x : Row} {i : Int} (h : clean x i) (t : Nat) (r : Int)
    (l : i<r) (u : r+2*↑t< -1) : frame x t r=false := by
  induction t generalizing r with
  | zero =>
    rw [Ruler.origin]
    exact h _ l (by omega)
  | succ t ih =>
    rw [HiddenTile.advance,ih _ l (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega)]
    rfl

theorem held {x : Row} {i : Int} (h : clean x i) (t : Nat) (u : i+2*↑t< -1) :
    frame x t i=x i := by
  induction t with
  | zero => exact congrFun (Ruler.origin x) _
  | succ t ih =>
    rw [HiddenTile.advance,ih (by omega),quiet h _ _ (by omega) (by omega),
      quiet h _ _ (by omega) (by omega)]
    cases x i <;> rfl

def burst (x : Row) (i : Int) (n : Nat) :=
  ∀ k<n,let y := frame x (2*k)
        y i=x i ∧ y (i-1)=x (i-1) ∧ y (i-2)=x (i-2) ∧ operation y i

theorem long {x : Row} {i : Int} (h : clean x i) (n : Nat) (l : i+4*↑n< -1) :
    burst x i n := by
  have f (k : Nat) (p : k<n) : operation (frame x (2*k)) i :=
    local_op _ _ (quiet h _ _ (by omega) (by omega)) (quiet h _ _ (by omega) (by omega))
      (quiet h _ _ (by omega) (by omega))
  intro k a
  refine ⟨held h _ (by omega),?_,?_,f k a⟩
  · induction k with
    | zero => rw [Nat.mul_zero,Ruler.origin]
    | succ k ih =>
      rw [Nat.mul_succ,Ruler.add,(f k (by omega)).2.2.1,ih (by omega)]
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,(f k (by omega)).2.2.2.1,ih (by omega)]

theorem growing (j n m : Nat) (h : 4*n≤j+1) :
    burst (epoch j m) (tap j) n :=
  long (live j m).2 n (by have := (depth j).2;omega)

theorem choice (j n m : Nat) (h : 4*n≤j+1) (d : Bool) :
    let y := replace (epoch j m) (tap j) d
    y (tap j)=d ∧ burst y (tap j) n := by
  refine ⟨by simp [replace],long ?_ n (by have := (depth j).2;omega)⟩
  intro r a b
  rw [replace,if_neg (by omega)]
  exact (live _ _).2 _ a b

/-- On one orbit the generated command can take either value
alongside every prescribed finite pattern on the deeper taps.
These are recurrent states. No intervention is used. -/
theorem available (j n b : Nat) (h : 4*n≤j+1) (d : Bool) (w : Nat → Bool) :
    ∃ q<2^(b+1),∀ m,
      let x := epoch j (q+2^(b+1)*m)
      armed x (tap j) ∧ x (tap j)=d ∧ burst x (tap j) n ∧
      ∀ k<b,x (tap (j+(k+1)))=w k := by
  obtain ⟨q,p,f⟩ := same_all j (b+1) (fun k => if k=0 then d else w (k-1))
  refine ⟨q,p,fun m => ⟨live _ _,?_,growing _ _ _ h,?_⟩⟩
  · exact f m 0 (by omega)
  intro k a
  simpa [epoch] using f m (k+1) (by omega)

end Rule30.Grid.DelayWord.Five
