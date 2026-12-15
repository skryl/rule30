import Rule30.DoubleRelaySlopeEdit

/-!
Take k+1 upper ones above the first two low Y digits. Every
remaining transfer changes the mode on the ordinary orbit.
One sign edit exchanges the two rates at all k+1 passes.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Fixed (Bits)

def ones (k : Nat) : Bits := List.replicate (k+1) true
def operand (k : Nat) : Bits := false::false::ones k

def visit : Nat → Nat → Nat
  | _,0 => 0
  | 0,_+1 => 0
  | k+1,i+1 => wait [] true (ones k)+visit k i

theorem nextOnes (k : Nat) : ones (k+1)=true::ones k := List.replicate_succ

theorem peak (k : Nat) : Frame.Peak (ones k) := by
  induction k with
  | zero => exact .one
  | succ k ih => rw [nextOnes];exact .more _ ih

theorem large (k : Nat) : value (ones k)+1=2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nextOnes,value,Nat.pow_succ,←ih,show true.toNat=1 by rfl]
    omega

theorem leading (k : Nat) : Pair.high (operand k)=ones k := by
  change Frame.trim (ones k)=_
  induction k with
  | zero => rfl
  | succ k ih => rw [nextOnes,Frame.trim,if_neg (by simp),ih]

theorem earlier {k i : Nat} (e : i<k) : visit k i<visit k (i+1) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rw [visit,visit];unfold wait;omega
    | succ i => rw [visit,visit];have := ih (i:=i) (by omega);omega

variable {k m : Nat} {q : Bool} {x y : Row}

theorem Fork.next (h : Fork m (ones (k+1)) x y q) :
    let t := wait [] true (ones k)
    Fork m (ones k) (run x t) (run y t) (!q) := by
  rw [nextOnes] at h
  have a := Fork.repeated (b:=true) [] (peak k) h
  rw [value,tm,dif_pos rfl] at a
  exact a

theorem Fork.chain (h : Fork m (ones k) x y q) (i : Nat) (e : i≤k) :
    let t := visit k i
    Fork m (ones (k-i)) (run x t) (run y t) (Layout.flip q i) := by
  induction k generalizing i x y q with
  | zero =>
    have : i=0 := by omega
    subst i
    exact h
  | succ k ih =>
    cases i with
    | zero => exact h
    | succ i =>
      dsimp only
      rw [visit,run_add,run_add,Nat.succ_sub_succ_eq_sub,Clock.alternate]
      exact ih h.next i (by omega)

theorem Fork.scale (h : Fork m (ones k) x y q) :
    max (receipts m x (ones k)) (receipts m y (ones k))=
      min (receipts m x (ones k)) (receipts m y (ones k))+2^(k+1) := by
  rw [h.distance,Nat.add_assoc,large]

theorem alternating (xs : Bits) (k : Nat) :
    let ys := operand k
    let t := Pair.age xs ys
    let m := Pair.digits xs ys
    let x := Pair.encoder.row (Pair.pack xs ys)
    let v := run x t
    let z := altered m v (ones k)
    let q := Pair.low (value xs)
    Switch m v (ones k) q ∧
    Window.History x (t+128) (Frame.head m (ones k)-88) (!Pair.answerBit xs ys) (Pair.time xs ys) ∧
    ∀ i≤k,
      let a := run v (143+visit k i)
      let d := run z (15+visit k i)
      let p := ones (k-i)
      Fork m p a d (Layout.flip q i) ∧
      max (receipts m a p) (receipts m d p)=min (receipts m a p) (receipts m d p)+2^(k-i+1) := by
  have e : Frame.Peak (Pair.high (operand k)) := by rw [leading];exact peak _
  obtain ⟨a,b⟩ := intervention xs (operand k) e
  rw [leading] at a b
  refine ⟨a,b,?_⟩
  intro i l
  have f := a.fork.chain i l
  dsimp only at f ⊢
  rw [run_add,run_add]
  exact ⟨f,f.scale⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
