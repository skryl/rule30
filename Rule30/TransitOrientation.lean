import Rule30.TransitCuts

/-!
If four two-bit extensions all split, one invariant ranking can be
used to distinguish all four pairs over a nearby point. The rank
comparison gives an orientation. Its second binary difference
changes at every tick.
-/
namespace Rule30.Transit.Cuts
open Arithmetic

private def code (a b : Nat) := (a+b)*(a+b)+a

private theorem code_order {a b c d : Nat} (lt : a+b < c+d) :
    code a b < code c d := by
  have k : a+b+1 ≤ c+d := lt
  have h := Nat.mul_le_mul k k
  rw [Nat.mul_succ, Nat.succ_mul] at h
  unfold code
  omega

private theorem code_eq {a b c d : Nat} (eq : code a b = code c d) : a = c ∧ b = d := by
  have r : a+b = c+d := by
    have l : ¬ a+b < c+d := fun lt => (Nat.ne_of_lt (code_order lt)) eq
    have g : ¬ c+d < a+b := fun lt => (Nat.ne_of_lt (code_order lt)) eq.symm
    omega
  unfold code at eq
  rw [r] at eq
  omega

private def mix (m n : Mark) : Mark where
  D x := m.D x ∧ n.D x
  score x := code (m.score x) (n.score x)
  dense := m.dense.inter m.isOpen n.dense
  stable x h := ⟨m.stable _ h.1,n.stable _ h.2⟩
  read := by
    rintro x ⟨h,k⟩
    obtain ⟨a,p⟩ := m.read _ h
    obtain ⟨b,q⟩ := n.read _ k
    refine ⟨a+b,fun y e => ?_⟩
    have j := p _ (Near.mono e (by omega))
    have l := q _ (Near.mono e (by omega))
    exact ⟨⟨j.1,l.1⟩,by rw [j.2,l.2]⟩
  fixed x h := by rw [m.fixed _ h.1,n.fixed _ h.2]

private def fork (D E : Domain) : Domain :=
  fun x => D (cons false x) ∧ E (cons true x)

private theorem fork_open {D E : Domain} (o : IsOpen D) (p : IsOpen E) :
    IsOpen (fork D E) := by
  intro x h
  obtain ⟨a,u⟩ := o.prepend false _ h.1
  obtain ⟨b,v⟩ := p.prepend true _ h.2
  exact ⟨a+b,fun y e => ⟨u _ (Near.mono e (by omega)),v _ (Near.mono e (by omega))⟩⟩

theorem together {x : X} (p : pair Split x) :
    ∃ m y, pair (apart m) y := by
  obtain ⟨⟨a,u⟩,⟨b,v⟩⟩ := p
  let j := mix a b
  have f := fork_open (apart_open a) (apart_open b)
  obtain ⟨n,h⟩ := f x ⟨u,v⟩
  have all := pair_dense (pair_dense j.dense j.isOpen) (pair_open j.isOpen)
  obtain ⟨y,e,dy⟩ := all n x
  have r := h y e
  exact ⟨j,y,⟨dy.1,fun eq => r.1.2 (code_eq eq).1⟩,⟨dy.2,fun eq => r.2.2 (code_eq eq).2⟩⟩

theorem simultaneous {x : X} (p : pair (pair Split) x) :
    ∃ m y, pair (pair (apart m)) y := by
  obtain ⟨⟨⟨a,u⟩,⟨b,v⟩⟩,⟨⟨c,w⟩,⟨d,z⟩⟩⟩ := p
  let j := mix (mix a b) (mix c d)
  have f := fork_open (fork_open (apart_open a) (apart_open b))
    (fork_open (apart_open c) (apart_open d))
  obtain ⟨n,h⟩ := f x ⟨⟨u,v⟩,⟨w,z⟩⟩
  have o := j.isOpen
  have all := pair_dense (pair_dense (pair_dense j.dense o) (pair_open o))
      (pair_open (pair_open o))
  obtain ⟨y,e,dy⟩ := all n x
  have r := h y e
  refine ⟨j,y,⟨⟨dy.1.1,?_⟩,⟨dy.1.2,?_⟩⟩,⟨⟨dy.2.1,?_⟩,⟨dy.2.2,?_⟩⟩⟩
  · exact fun eq => r.1.1.2 (code_eq (code_eq eq).1).1
  · exact fun eq => r.1.2.2 (code_eq (code_eq eq).1).2
  · exact fun eq => r.2.1.2 (code_eq (code_eq eq).2).1
  · exact fun eq => r.2.2.2 (code_eq (code_eq eq).2).2

def Law (D : Domain) (g : Signal → Bool) : Prop :=
  ∃ h, Invariant D ∧ Local D h ∧ ∀ x, D x → (h (next x) ^^ h x) = g (key x)

theorem orientation (m : Mark) : Law (apart m) (fun s => s.1 || s.2) := by
  let h (x : X) := decide (m.score (cons false x) < m.score (cons true x))
  refine ⟨h,apart_invariant m,?_,?_⟩
  · rintro x ⟨⟨d,e⟩,u⟩
    obtain ⟨n,a⟩ := m.read _ d
    obtain ⟨r,b⟩ := m.read _ e
    refine ⟨n+r,fun y q => ?_⟩
    have k := a _ (Near.mono (Near.cons false q) (by omega))
    have l := b _ (Near.mono (Near.cons true q) (by omega))
    exact ⟨⟨⟨k.1,l.1⟩,by rw [k.2,l.2]; exact u⟩, by unfold h; rw [k.2,l.2]⟩
  · intro x dx
    have a := m.fixed _ dx.1.1
    have b := m.fixed _ dx.1.2
    rw [next_cons] at a b
    change (_ ^^ _) = (x.val 0 || x.val 1)
    unfold h
    cases e : x.val 0 || x.val 1 <;> rw [e] at a b <;> simp only [Bool.false_xor,
      Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false] at a b
    · rw [a,b,Bool.xor_self]
    · rw [a,b]
      have ne := dx.2
      by_cases lt : m.score (cons false x) < m.score (cons true x)
      · simp [lt,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
      · have gt : m.score (cons true x) < m.score (cons false x) := by omega
        simp [lt,gt]

theorem Law.diff {D : Domain} {g : Signal → Bool} (l : Law D g) :
    Law (pair D) (derivative g) := by
  obtain ⟨h,s,a,e⟩ := l
  let k (x : X) := h (cons false x) ^^ h (cons true x)
  refine ⟨k,pair_invariant s,?_,?_⟩
  · intro x dx
    obtain ⟨n,u⟩ := a _ dx.1
    obtain ⟨m,v⟩ := a _ dx.2
    refine ⟨n+m,fun y q => ?_⟩
    have p := u _ (Near.mono (Near.cons false q) (by omega))
    have r := v _ (Near.mono (Near.cons true q) (by omega))
    exact ⟨⟨p.1,r.1⟩,by unfold k; rw [p.2,r.2]⟩
  · intro x dx
    have a := e _ dx.1
    have b := e _ dx.2
    rw [next_cons] at a b
    change (k (next x) ^^ k x) = (g (key (cons false x)) ^^ g (key (cons true x)))
    rw [← a, ← b]
    unfold k
    generalize (x.val 0 || x.val 1) = j
    exact (show ∀ j c d p q : Bool,
      ((c ^^ d) ^^ (p ^^ q)) =
      (((if j then d else c) ^^ p) ^^ ((if j then c else d) ^^ q)) by decide)
      j _ _ _ _ |>.trans (by cases j <;> rfl)

theorem alternating (m : Mark) : Law (pair (pair (apart m))) (fun _ => true) := by
  have e : derivative (derivative (fun s => s.1 || s.2)) = fun _ => true := by
    funext s
    cases s <;> rfl
  exact e ▸ (orientation m).diff.diff

/-- Every finite prefix can occur twice at an odd time difference. -/
def OddReturn : Prop :=
  ∀ n (x : X), ∃ y t, Near n x y ∧ Near n x (steps y (2*t+1))

theorem OddReturn.excludes {D : Domain} (h : OddReturn) (u : Law D (fun _ => true))
    (x : X) : ¬ D x := by
  rintro dx
  obtain ⟨f,s,l,e⟩ := u
  obtain ⟨n,a⟩ := l x dx
  obtain ⟨y,t,r,q⟩ := h n x
  have flip (i : Nat) : f (steps y (i+1)) = !(f (steps y i)) := by
    exact (show ∀ a b : Bool, (a ^^ b) = true → a = !b by decide) _ _
      (e _ (s.steps (a _ r).1 i))
  have even (k : Nat) : f (steps y (2*k)) = f y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by omega,flip,flip,
        Bool.not_not,ih]
  have b := (a _ q).2.trans (a _ r).2.symm
  rw [flip,even] at b
  exact (show ∀ v : Bool, (!v) ≠ v by decide) _ b

theorem OddReturn.not_all (h : OddReturn) (x : X) : ¬ pair (pair Split) x := by
  intro p
  obtain ⟨m,y,a⟩ := simultaneous p
  exact h.excludes (alternating m) y a

end Rule30.Transit.Cuts
