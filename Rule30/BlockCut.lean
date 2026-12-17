import Rule30.Ruler
import Rule30.Arithmetic
import Rule30.TransitFrontPairs

/-!
A restriction on a tape whose legal states can be joined freely across
one boundary. Work in coordinates moving east by one cell per tick.
If a physical evolution of the eastern side supplies a word of controls,
closure under joining permits us to test that word on every legal west.
Different tests need not be realizable successively on a physical orbit.
-/
namespace Rule30.BlockCut
open Arithmetic Ruler

def Seen (L : Row → Prop) (j : Int) (a : Tape) :=
  ∃ x, L x ∧ strip x j 0 = a

/-- Freely join two legal rows at the cut j | j+1. -/
def Splice (L : Row → Prop) (j : Int) :=
  ∀ x y, L x → L y → ∃ z, L z ∧ (∀ i ≤ j, z i = x i) ∧ ∀ i > j, z i = y i

def Closed (L : Row → Prop) (p : Nat) := ∀ x, L x → L (frame x p)

/-- A strip action compatible with the allowed tapes. -/
def Permits (A : Tape → Prop) (w : List Signal) :=
  ∀ x, A x → A (scan w x)

/-- At a given index a compatible operation restores all earlier bits
and changes the selected bit on at least one input, possibly illegal. -/
def Switch (A : Tape → Prop) (i : Nat) :=
  ∃ w x, Permits A w ∧ Agree i (scan w x) x ∧ scan w x i ≠ x i

def Drives (A : Tape → Prop) (n : Nat) :=
  ∀ x y, ∃ w, Permits A w ∧ Agree n (scan w x) y

variable {p i n : Nat} {A : Tape → Prop} {w u : List Signal}
    {L : Row → Prop} {j : Int}

theorem Closed.after (c : Closed L p) {x : Row} (a : L x) (n : Nat) :
    L (frame x (p*n)) := by
  induction n with
  | zero => simpa [Ruler.origin] using a
  | succ n ih => rw [Nat.mul_succ,Ruler.add]; exact c _ ih

theorem Splice.reuse (h : Splice L j) (c : Closed L p) {y : Row} (b : L y) :
    Permits (Seen L j) (trace y j p) := by
  rintro _ ⟨x,a,rfl⟩
  obtain ⟨z,l,e,f⟩ := h _ _ a b
  have west : strip x j 0 = strip z j 0 := by
    funext i; exact (e _ (by omega)).symm
  have east (t : Nat) : edge y j t = edge z j t := by
    have same := Ruler.same (a:=j+1) (x:=z) (y:=y) (fun i hi => f _ (by omega)) t
    unfold edge Cascade.frame
    have u (i : Int) (l : i<0) :
        run y t (j+↑t-i) = run z t (j+↑t-i) := by
      simpa [Ruler.frame,show j-i+↑t=j+↑t-i by omega] using (same (j-i) (by omega)).symm
    rw [u _ (by decide),u _ (by decide)]
  have tr (t : Nat) : trace y j t = trace z j t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [trace,trace,ih,east]
  refine ⟨frame z p,c z l,?_⟩
  rw [west,tr,physical]
  funext i
  simp only [strip,Cascade.frame,run,Ruler.frame]
  congr 1; omega

theorem Permits.join (a : Permits A w) (b : Permits A u) : Permits A (w++u) :=
  fun x e => by rw [scan_append]; exact b _ (a x e)

theorem Switch.lift (s : Switch A i) (h : Drives A i) : Drives A (i+1) := by
  obtain ⟨m,z,b,c,d⟩ := s
  intro x y
  obtain ⟨r,g,f⟩ := h x z
  obtain ⟨q,l,k⟩ := h z y
  let a := scan r x
  have e : Agree i (scan m a) a :=
    fun j hj => ((packet m).preserve f j hj).trans ((c j hj).trans (f j hj).symm)
  have ne : scan m a i ≠ a i := by
    have u := packet m a z i f
    intro t
    rw [t] at u
    exact d (Bool.xor_right_inj.mp u)
  have last : scan q (scan m a) i ≠ scan q a i := by
    intro t
    have u := packet q _ _ i e
    rw [t] at u
    exact ne (by simpa using u.symm)
  have lo : Agree i (scan q a) y :=
    fun j hj => ((packet q).preserve f j hj).trans (k j hj)
  by_cases eq : scan q a i = y i
  · refine ⟨r++q,g.join l,?_⟩
    rw [scan_append]
    intro j lt
    by_cases p : j=i
    · rw [p]; exact eq
    exact lo j (by omega)
  · refine ⟨(r++m)++q,(g.join b).join l,?_⟩
    rw [scan_append,scan_append]
    intro j lt
    by_cases p : j=i
    · rw [p]
      exact (show ∀ u v w : Bool, u≠v → v≠w → u=w by decide) _ _ _ last eq
    exact ((packet q).preserve e j (by omega)).trans (lo j (by omega))

theorem accessible (s : ∀ i, Switch A i) (n : Nat) : Drives A n := by
  induction n with
  | zero => exact fun x _ => ⟨[],fun _ h => h,fun _ h => nomatch h⟩
  | succ n ih => exact (s n).lift ih

theorem all_west (a : ∃ x, L x) (s : ∀ i, Switch (Seen L j) i) (n : Nat) (v : Tape) :
    ∃ x, L x ∧ Agree n (strip x j 0) v := by
  obtain ⟨y,b⟩ := a
  obtain ⟨w,c,d⟩ := accessible s n (strip y j 0) v
  obtain ⟨x,e,f⟩ := c _ ⟨y,b,rfl⟩
  exact ⟨x,e,by rw [f];exact d⟩

def empty : Row := fun _ => false

theorem blank_once (a : L empty) (h : Splice L j) (c : Closed L 1) (i : Nat) :
    Switch (Seen L j) (i+1) := by
  let v : Tape := fun k => decide (k=i)
  refine ⟨trace empty j 1,v,h.reuse c a,?_,?_⟩
  · change Agree (i+1) (act (false,false) v) v
    intro k lt
    match k with
    | 0 => simp [act,drive]
    | 1 => simp [act,drive,v,show 0≠i by omega]
    | n+2 => simp [act,drive,v,show n≠i by omega,show n+1≠i by omega]
  · change act (false,false) v (i+1) ≠ v (i+1)
    cases i <;> simp [act,drive,v]

/-- A single physical arrival at the cut provides the base case. -/
theorem contact (h : Splice L j) (c : Closed L 1) {x : Row} (b : L x)
    (hit : (x (j+1) || x (j+2)) = true) : Switch (Seen L j) 0 := by
  refine ⟨trace x j 1,fun _ => false,h.reuse c b,(fun _ h => nomatch h),?_⟩
  change (false ^^ (x (j+↑(0:Nat)-(-1)) || x (j+↑(0:Nat)-(-2)))) ≠ false
  rw [show j+↑(0:Nat)-(-1)=j+1 by omega,show j+↑(0:Nat)-(-2)=j+2 by omega,hit]
  decide


theorem once (a : L empty) (h : Splice L j) (c : Closed L 1)
    {x : Row} {b : Int} (l : L x) (e : Center.Edge x b) (far : j < b)
    (n : Nat) (v : Tape) : ∃ y, L y ∧ Agree n (strip y j 0) v := by
  let t := ((b-j-1)/2).toNat
  have a1 : b-2*(t:Int) = j+1 ∨ b-2*(t:Int) = j+2 := by unfold t;omega
  have hit : (frame x t (j+1) || frame x t (j+2)) = true := by
    rw [Bool.or_eq_true]
    rcases a1 with k|k
    · exact Or.inl (by rw [frame,show j+1+↑t=b-↑t by omega];exact (e.after t).1)
    · exact Or.inr (by rw [frame,show j+2+↑t=b-↑t by omega];exact (e.after t).1)
  apply all_west ⟨_,a⟩ _ n v
  intro i
  cases i with
  | zero => exact contact h c (by simpa using c.after l t) hit
  | succ i => exact blank_once a h c i

/-- Every nonmember has a rejecting suffix. -/
def Complete (L : Row → Prop) := ∀ x, (∀ a, ∃ y, L y ∧ ∀ i ≥ a, x i = y i) → L x

def FiniteEast (L : Row → Prop) := ∀ x, L x → ∃ b, ∀ i > b, x i = false

private theorem inverse_odd (q n : Nat) (odd : q%2=1) :
    ∃ r k, q*r = 1 + 2^n*k := by
  induction n with
  | zero => exact ⟨1,q-1,by simp;omega⟩
  | succ n ih =>
    obtain ⟨r,k,e⟩ := ih
    by_cases a : k%2=0
    · exact ⟨r,k/2,by
        rw [e,Nat.pow_succ,Nat.mul_assoc,show 2*(k/2)=k by omega]⟩
    · exact ⟨r+2^n,(k+q)/2,by
        rw [Nat.mul_add,e,Nat.pow_succ,Nat.mul_assoc,show 2*((k+q)/2)=k+q by omega,
          Nat.mul_add,Nat.mul_comm q, Nat.add_assoc]⟩

theorem reduce {q : Nat} (s : Complete L) (f : FiniteEast L) (odd : q%2=1)
    (c : Closed L (p*q)) : Closed L p := by
  intro x a
  obtain ⟨b,stop⟩ := f x a
  apply s
  intro j
  let n := (b-j).toNat+1
  obtain ⟨r,k,e⟩ := inverse_odd q n odd
  refine ⟨_,c.after a r,?_⟩
  intro i hi
  have rep (k : Nat) : frame x (p+2^n*k) i = frame x p i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have g := Cascade.prefix_period x b stop n (p+2^n*k) (b-i) (by unfold n;omega)
      unfold Cascade.frame at g
      rw [Nat.mul_succ,←Nat.add_assoc,← ih]
      unfold frame
      rw [show b+↑(p+2^n*k+2^n)-(b-i)=i+↑(p+2^n*k+2^n) by omega,
        show b+↑(p+2^n*k)-(b-i)=i+↑(p+2^n*k) by omega] at g
      exact g
  rw [Nat.mul_assoc,e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p,rep]

theorem odd {q : Nat} (s : Complete L) (f : FiniteEast L) (a : L empty)
    (h : Splice L j) (c : Closed L q) (o : q%2=1)
    {x : Row} {b : Int} (l : L x) (e : Center.Edge x b) (far : j < b)
    (n : Nat) (v : Tape) : ∃ y, L y ∧ Agree n (strip y j 0) v :=
  once a h (reduce s f o (by simpa using c)) l e far n v

end Rule30.BlockCut
