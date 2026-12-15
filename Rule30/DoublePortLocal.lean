import Rule30.DoublePortLoad

/-!
At fixed precision the modular reader needs only a bounded strip.
A single bound works at all command dates and on any lower context.
This is a statement about the moving 30-ray port and its lower
payload. It requires no bound on the width of the full current row.
-/
namespace Rule30.Double.Depth
open Ruler Rotor.Front.Pair.Compass
open Bell.Port (Lane)
open Mask (Table)

private structure Near (a : Int) (c d : Lane) : Prop where
  pos : c.a=d.a
  period : c.p=d.p
  same : ∀ i≥a, c.x i=d.x i

variable {a : Int} {c d : Lane}

private theorem Near.grows (h : Near a c d) (l : a≤c.a-1) : c.grows=d.grows := by
  rw [Lane.grows,Lane.grows,← h.pos,← h.period,Ruler.same h.same c.p _ l,h.same _ l]

private theorem Near.lower (h : Near a c d) (l : a≤c.a-1) : Near a c.lower d.lower := by
  simp only [Lane.lower,Lane.view,Lane.drop,← h.pos,← h.period,← h.same _ l]
  split
  · exact ⟨rfl,rfl,Ruler.same h.same _⟩
  exact ⟨rfl,rfl,h.same⟩

private theorem Near.find (h : Near a c d) (l : a≤c.a-3) :
    Near a c.find d.find ∧ c.a-2≤c.find.a := by
  have m := h.lower (by omega)
  have e : c.lower.a=c.a-1 := rfl
  have w : c.lower.lower.a=c.lower.a-1 := rfl
  rw [Lane.find,Lane.find,← h.grows (by omega),← m.grows (by omega)]
  split
  · split
    · exact ⟨m.lower (by omega),by omega⟩
    exact ⟨m,by omega⟩
  exact ⟨h,by omega⟩

private theorem Near.read (h : Near a c d) (n : Nat) (l : a≤c.a-3*n) :
    c.read n=d.read n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨f,b⟩ := h.find (by omega)
    have g : c.grab=d.grab := by
      rw [Lane.grab,Lane.grab,← f.pos,f.same _ (by omega)]
    have k : Near a c.next d.next := by
      simp only [Lane.next,← f.pos,← f.period]
      exact ⟨rfl,rfl,f.same⟩
    rw [Lane.read,Lane.read,g,ih k (by change a≤c.find.a-1-3*n;omega)]

private theorem first_same {x y : Nat → Bool} (n : Nat) (h : ∀ i≤n, x i=y i) :
    Odometer.first x n=Odometer.first y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Odometer.first,Odometer.first,ih (fun i l => h i (by omega)),
      h _ (Nat.le.step (Odometer.first_spec y n).1)]

variable {x y : Row}

theorem wait_same (h : ∀ i≥a, x i=y i) (l : a≤0) :
    wait x=wait y := by
  apply first_same
  intro i _
  have g := Ruler.same h (64*i)
  simp only [checkpoint,g 12 (by omega),g 9 (by omega),g 3 (by omega),
    Ruler.same g 19 6 (by omega),Ruler.same g 10 4 (by omega),Ruler.same g 14 1 (by omega)]

private theorem skip_same (h : ∀ i≥a, x i=y i) (w p : Nat)
    (l : a≤ -(↑(w+2*p:Nat):Int)) : skip x w p=skip y w p := by
  have e : detect x w p=detect y w p := by
    unfold detect
    congr 2
    apply first_same
    intro i hi
    rw [h _ (by omega),Ruler.same h p _ (by omega)]
  have b : a≤detect y w p := by
    unfold detect
    exact Int.le_trans l (Int.neg_le_neg (Int.ofNat_le.mpr (Odometer.first_spec ..).1))
  rw [skip,skip,e,h _ b]

theorem align_same (h : ∀ i≥a, x i=y i) (w p k : Nat)
    (l : a≤ -(↑(w+2*p*2^k:Nat):Int)) : align x w p k=align y w p k := by
  induction k generalizing x y p with
  | zero => rfl
  | succ k ih =>
    have u := Nat.le_mul_of_pos_right (2*p) (Nat.two_pow_pos (k+1))
    have f := skip_same h w p (by omega)
    have e : 2*(p+p)*2^k=2*p*2^(k+1) := by
      rw [Nat.pow_succ,Nat.mul_add,Nat.add_mul,← Nat.mul_assoc (2*p),Nat.mul_two]
    rw [align,align,f,ih (Ruler.same h _) _ (by rw [e];exact l)]

/-- A permanent lane under any fixed reference head needs at most
three extra cells per recovered bit, at any starting phase. -/
theorem lane_same_at (h : ∀ i≥a, x i=y i) (j : Int) (p n : Nat)
    (b : a≤j-3*↑n) : (Lane.mk j p x).read n=(Lane.mk j p y).read n := by
  have e : Near a ⟨j,p,x⟩ ⟨j,p,y⟩ := ⟨rfl,rfl,h⟩
  exact e.read n b

theorem lane_same (h : ∀ i≥a, x i=y i) (n : Nat)
    (b : a≤0-3*↑n) : (Lane.mk 0 4096 x).read n=(Lane.mk 0 4096 y).read n :=
  lane_same_at h 0 4096 n b

private theorem scan_same (h : ∀ i≥a, x i=y i) (n : Nat)
    (b : a≤0-3*↑(n+1:Nat)) : scan x n=scan y n := by
  exact congrArg trim (lane_same h (n+1) b)

theorem local_decode (k : Nat) (h : ∀ i≥ -(↑(radius k):Int), x i=y i) :
    decode x k=decode y k := by
  have z := wait_same h (by omega)
  have g := Ruler.same h (64*wait y)
  have f := scan_same g (18+k) (by unfold radius budget;omega)
  have u := align_same g (budget (18+k)) 4096 k (by unfold radius;omega)
  rw [decode,decode,z,f,u]

/-- An arbitrary lower half-line can be present throughout all
subsequent commands. The same finite reader works on every visit. -/
theorem payload (m : Table) (k : Nat) (s : State)
    (h : ∀ i≥ -(↑(radius k):Int), x i=load m k s i) (n : Nat) :
    decode (frame x (64*n)) k=(m,residue k (Mask.atTime m s n)) := by
  rw [local_decode k (Ruler.same h _),forever]

end Rule30.Double.Depth
