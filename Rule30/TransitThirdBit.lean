import Rule30.TransitDichotomy

/-!
For an invariant label obeying the branch rule, a one has exactly
three grandchildren marked one. On each such grandchild, comparing
the labels of its children gives the change of the next bit. On the
remaining grandchild we can use that physical bit itself. The four
changes together have odd parity on each tick.
-/
namespace Rule30.Transit.Cuts

def delta (h : X → Bool) (x : X) := h (cons false x) ^^ h (cons true x)

def change (h : X → Bool) (x : X) := h (next x) ^^ h x

def front (e : X → Bool) (x : X) := e (cons false x)

def rank (e : X → Bool) := delta (delta (front e))

def drive (x : X) := x.val 0 || x.val 1

def Rule (D : Domain) (e : X → Bool) :=
  ∀ x, D x → pair D x →
    (e x).toNat + (e (cons false x)).toNat + (e (cons true x)).toNat = 2

def Deep (D : Domain) : Domain :=
  fun x => D x ∧ pair D x ∧ pair (pair D) x ∧ pair (pair (pair D)) x

variable {D : Domain} {e : X → Bool}

theorem commute (h : X → Bool) (x : X) :
    change (delta h) x = delta (change h) x := by
  unfold delta change
  rw [next_cons,next_cons]
  generalize (x.val 0 || x.val 1) = j
  exact (show ∀ j a b c d : Bool,
      ((a ^^ b) ^^ (c ^^ d)) =
      (((if j then b else a) ^^ c) ^^ ((if j then a else b) ^^ d)) by decide)
    j _ _ _ _ |>.trans (by cases j <;> rfl)

theorem delta_local (l : Local D e) : Local (pair D) (delta e) := by
  intro x dx
  obtain ⟨n,p⟩ := l _ dx.1
  obtain ⟨m,q⟩ := l _ dx.2
  refine ⟨n+m,fun y k => ?_⟩
  have a := p _ (Near.mono (Near.cons false k) (by omega))
  have b := q _ (Near.mono (Near.cons true k) (by omega))
  exact ⟨⟨a.1,b.1⟩,by unfold delta;rw [a.2,b.2]⟩

theorem rank_local (l : Local D e) : Local (pair (pair (pair D))) (rank e) := by
  apply delta_local
  apply delta_local
  intro x dx
  obtain ⟨n,p⟩ := l _ dx.1
  obtain ⟨m,q⟩ := l _ dx.2
  refine ⟨n+m,fun y k => ?_⟩
  have a := p _ (Near.mono (Near.cons false k) (by omega))
  have b := q _ (Near.mono (Near.cons true k) (by omega))
  exact ⟨⟨a.1,b.1⟩,a.2⟩

theorem front_change (u : ∀ x, D x → e (next x) = e x)
    (r : Rule D e) (x : X) (d : D x) (p : pair D x) :
    change (front e) x = (e x && drive x) := by
  have a := u _ p.1
  have b := u _ p.2
  rw [next_cons] at a b
  have k := r x d p
  unfold change front drive
  cases v : x.val 0 || x.val 1 <;> rw [v] at a b
  · change e (cons false (next x)) = e (cons false x) at a
    rw [a,Bool.xor_self,Bool.and_false]
  · change e (cons false (next x)) = e (cons true x) at b
    rw [b,Bool.and_true]
    exact (show ∀ a b c : Bool, a.toNat + b.toNat + c.toNat = 2 →
      (c ^^ b) = a by decide) _ _ _ k

theorem grand_total (r : Rule D e) {x : X} (d : Deep D x) (a : e x = true) :
    (e (cons false (cons false x))).toNat + (e (cons true (cons false x))).toNat +
      (e (cons false (cons true x))).toNat + (e (cons true (cons true x))).toNat = 3 := by
  have p := r x d.1 d.2.1
  have u := r _ d.2.1.1 d.2.2.1.1
  have v := r _ d.2.1.2 d.2.2.1.2
  rw [a] at p
  rw [show true.toNat = 1 from rfl] at p
  omega

theorem fourth (r : Rule D e) {x : X} (d : Deep D x) (a : e x = true) :
    ∃ b c, e (cons b (cons c x)) = false := by
  have g := grand_total r d a
  by_cases z : e (cons false (cons false x)) = false
  · exact ⟨false,false,z⟩
  by_cases p : e (cons true (cons false x)) = false
  · exact ⟨true,false,p⟩
  by_cases q : e (cons false (cons true x)) = false
  · exact ⟨false,true,q⟩
  exact ⟨true,true,(show ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 3 →
    a ≠ false → b ≠ false → c ≠ false → d = false by decide) _ _ _ _ g z p q⟩

theorem rank_change (u : ∀ x, D x → e (next x) = e x) (r : Rule D e)
    {x : X} (d : Deep D x) (a : e x = true) (b c : Bool)
    (s : e (cons b (cons c x)) = false) :
    (change (rank e) x ^^ drive (cons b (cons c x))) = true := by
  have g := grand_total r d a
  unfold rank
  rw [commute]
  unfold delta
  change ((change (delta (front e)) (cons false x) ^^
    change (delta (front e)) (cons true x)) ^^ _) = true
  rw [commute,commute]
  unfold delta
  rw [front_change u r _ d.2.2.1.1.1 d.2.2.2.1.1,
      front_change u r _ d.2.2.1.1.2 d.2.2.2.1.2,
      front_change u r _ d.2.2.1.2.1 d.2.2.2.2.1,
      front_change u r _ d.2.2.1.2.2 d.2.2.2.2.2]
  have law : ∀ a b c d i j : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 3 →
      (if j then (if i then d else c) else (if i then b else a)) = false →
      ((((a && false) ^^ (b && true)) ^^ ((c && true) ^^ (d && true))) ^^ (i || j)) = true :=
    by decide
  exact law _ _ _ _ b c g (by cases b <;> cases c <;> exact s)

end Rule30.Transit.Cuts
