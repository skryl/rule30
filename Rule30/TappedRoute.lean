import Rule30.TappedPhysical

/-!
Changing one tap, with the intervening non-tap sites put in their
corresponding phase, changes the future updates of every tap in an
arbitrarily long interval. No other tap is changed initially. The
ordinary source is a high bit just written by the decrement.
-/
namespace Rule30.Ruler.Tapped
variable (e : Engine) (i t : Nat)

theorem scale (d : Nat) : e.spacing (i+d) = e.spacing i*2^d := by
  simp only [Engine.spacing,Nat.pow_add,Nat.mul_assoc]

/-- Extend a phase change to one further site, keeping its old tap. -/
theorem align (d : Nat) :
    ∃ r < 2^(d+1), r%2=1 ∧
      ∀ j, i<j → j≤i+d → bitAt e i t j r = bitAt e i t j 0 := by
  induction d with
  | zero => exact ⟨1,by decide,rfl,fun j h g => by omega⟩
  | succ d ih =>
    obtain ⟨r,lt,odd,h⟩ := ih
    by_cases eq : bitAt e i t (i+(d+1)) r=bitAt e i t (i+(d+1)) 0
    · refine ⟨r,by rw [Nat.pow_succ _ (d+1)];omega,odd,?_⟩
      intro j lo hi
      by_cases p : j=i+(d+1)
      · rw [p];exact eq
      exact h j lo (by omega)
    refine ⟨r+2^(d+1),by rw [Nat.pow_succ _ (d+1)];omega,by rw [Nat.pow_succ];omega,?_⟩
    intro j lo hi
    by_cases p : j=i+(d+1)
    · rw [p,anti_at e i t (d+1)]
      exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ eq
    rw [← h j lo (by omega)]
    have f := order e (a:=j) (b:=i+(d+1)) (by omega)
    unfold bitAt row atStep
    rw [Nat.mul_add,← scale e i (d+1),
      show t+(e.spacing i*r+e.spacing (i+(d+1)))=e.spacing (i+(d+1))+(t+e.spacing i*r)
        by omega]
    exact (e.shift (i+(d+1)) _).2 _ f

def patch (d r : Nat) : Row := fun k =>
  if e.fromSite (i+d) ≤ k then row e i t r k else frame e.x t k

theorem single {d r : Nat} (odd : r%2=1)
    (h : ∀ j, i<j → j≤i+d → bitAt e i t j r=bitAt e i t j 0) :
    OneTap e i (frame e.x t) (patch e i t d r) ∧
    ∀ j, j≤e.fromSite (i+d) ∨ e.fromSite i<j →
      patch e i t d r j = frame e.x t j ∨ d=0 := by
  have zero : row e i t 0 = frame e.x t := by simp [row,atStep]
  have above (k : Int) (hk : e.fromSite i<k) : row e i t r k=frame e.x t k := by
    rw [row,atStep,Nat.add_comm]
    exact e.intact i r t k hk
  constructor
  · intro j
    by_cases eq : j=i
    · subst j
      have lt : e.fromSite (i+d) ≤ e.fromSite i := by
        by_cases a : d=0
        · rw [a];exact Int.le_refl _
        exact Int.le_of_lt (order e (by omega))
      rw [patch,if_pos lt,row,atStep,Nat.add_comm]
      exact (e.parity i r t).trans (by simp [odd,Engine.fromSite])
    simp only [show decide (j=i)=false by simp [eq],Bool.xor_false]
    rw [patch]
    split
    · rcases Nat.lt_or_gt_of_ne eq with lo|hi
      · exact above _ (order e lo)
      have b : j≤i+d := by
        by_cases le : j≤i+d
        · exact le
        have z := order e (a:=i+d) (b:=j) (by omega)
        omega
      have c := h j hi b
      rw [bitAt,bitAt,zero] at c
      exact c
    rfl
  intro j hj
  by_cases nz : d=0
  · exact .inr nz
  left
  rw [patch]
  split
  · by_cases p : j=e.fromSite (i+d)
    · rw [p]
      have a := h (i+d) (by omega) (by omega)
      rw [bitAt,bitAt,zero] at a
      exact a
    exact above _ (by omega)
  rfl

namespace Anti
variable {f : Stream} {P r : Nat}

/-- On an anti-periodic track no odd shift can be invisible, even for
a single half-cycle. -/
theorem difference (h : Anti f P) (pos : 0<P) (odd : r%2=1) :
    ∃ k < P, f k ≠ f (k+r) := by
  apply Classical.byContradiction
  intro no
  have same (k : Nat) : f k=f (k+r) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases lo : k<P
      · exact Classical.byContradiction (fun neq => no ⟨k,lo,neq⟩)
      obtain ⟨j,rfl⟩ : ∃ j, k=j+P := ⟨k-P,by omega⟩
      rw [show j+P+r=j+r+P by omega,h,h,ih j (by omega)]
  have chain (k : Nat) : f (k*r)=f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← same,ih]
  have even (k : Nat) : f (P*(2*k))=f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two,h.double,ih]
  have ne := chain P
  rw [show r=2*(r/2)+1 by omega,Nat.mul_succ,h,even] at ne
  simp at ne

theorem prior (h : Anti f P) (pos : 0<P) (odd : r%2=1) (eq : f 0=f r) :
    ∃ k < P, ∀ n,
      let s := k+P*n
      f s=f (s+r) ∧ f (s+1)≠f (s+1+r) := by
  obtain ⟨m,lt,ne⟩ := h.difference pos odd
  have step (j : Nat) (a : f j≠f (j+r)) :
      ∃ k < j, f k=f (k+r) ∧ f (k+1)≠f (k+1+r) := by
    induction j with
    | zero => exact False.elim (a (by simpa))
    | succ j ih =>
      by_cases e : f j=f (j+r)
      · exact ⟨j,by omega,e,a⟩
      obtain ⟨k,b,c⟩ := ih e
      exact ⟨k,by omega,c⟩
  obtain ⟨k,b,c,d⟩ := step _ ne
  refine ⟨k,by omega,fun n => ?_⟩
  dsimp only
  induction n with
  | zero => simpa using And.intro c d
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc k,show k+P*n+P+r=k+P*n+r+P by omega,
      show k+P*n+P+1=k+P*n+1+P by omega,show k+P*n+1+P+r=k+P*n+1+r+P by omega,
      h,h,h,h]
    exact (show ∀ a b c d : Bool, a=b ∧ c≠d → (!a)=(!b) ∧ (!c)≠(!d) by decide) _ _ _ _ ih

end Anti

def Reaches (y : Row) (d : Nat) :=
  ∀ m, 0<m → m≤d →
    ∃ k < 2^m, ∀ n,
      let j := e.fromSite (i+m)
      let s := k+2^m*n
      row e i t s j=frame y (e.spacing i*s) j ∧
      row e i t (s+1) j ≠ frame y (e.spacing i*(s+1)) j

theorem propagates (d : Nat) :
    ∃ y, OneTap e i (frame e.x t) y ∧
      (∀ j, j<e.fromSite (i+d) ∨ e.fromSite i<j → y j=frame e.x t j) ∧
      Reaches e i t y d := by
  obtain ⟨r,_,odd,h⟩ := align e i t d
  let y := patch e i t d r
  obtain ⟨one,elsewhere⟩ := single e i t odd h
  refine ⟨y,one,?_,?_⟩
  · intro j hj
    rcases hj with a|a
    · exact if_neg (by omega)
    unfold y patch
    split
    · rw [row,atStep,Nat.add_comm]
      exact e.intact i r t j a
    rfl
  intro m lo hi
  have le : e.fromSite (i+d) ≤ e.fromSite (i+m) := by
    rcases Nat.eq_or_lt_of_le hi with eq|lt
    · rw [eq];exact Int.le_refl _
    exact Int.le_of_lt (order e (by omega))
  have forward (k : Nat) :
      frame y (e.spacing i*k) (e.fromSite (i+m)) = bitAt e i t (i+m) (k+r) := by
    have a : ∀ j ≥ e.fromSite (i+d), y j=row e i t r j := fun _ p => if_pos p
    rw [same a _ _ le,step_row,Nat.add_comm r k];rfl
  have b := anti_at e i t m
  obtain ⟨k,lt,a⟩ := b.prior (Nat.pow_pos (by decide)) odd
    (h _ (by omega) (by omega)).symm
  refine ⟨k,lt,fun n => ?_⟩
  dsimp only
  rw [forward,forward]
  exact a n

/-- At any scale and from any late starting time, an actual borrow is
followed by the response above. Every receiving bank also has a valid
controller on the same orbit starting at the time its tap changes. -/
theorem route (start : Nat) (z : Bool) :
    ∃ r < 8, ∃ k < 16,
      let s := atStep e i start r
      let q := wires e i s
      let finish := atStep e i s (k+1)
      q.Good ∧ q.X k=0 ∧ q.Y k=2*z.toNat ∧
      q.Y (k+1)=(q.Y k+3)%4 ∧ q.z (k+1) ≠ q.z k ∧
      frame e.x finish (e.fromSite (i+3))=q.z (k+1) ∧
      (∀ d, ∃ y, OneTap e (i+3) (frame e.x finish) y ∧
        (∀ j, j<e.fromSite (i+3+d) ∨ e.fromSite (i+3)<j → y j=frame e.x finish j) ∧
        Reaches e (i+3) finish y d) ∧
      ∀ j s, ∃ c p, Interface e j (finish+s) c p := by
  obtain ⟨r,lt,g⟩ := calibrate e i start
  obtain ⟨k,b,x,y,n,a⟩ := Tracks.borrow _ g z
  exact ⟨r,lt,k,b,g,x,y,n,a,rfl,propagates e (i+3) _,fun j s => ready e j _⟩

end Rule30.Ruler.Tapped
