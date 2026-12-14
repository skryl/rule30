import Rule30.TappedPrefix

/-!
Four generated pairs, compared against any supplied pair. A single
next digit accumulates the comparisons in the physical source.
The lag and polarity are fixed once for a given clock and query.
-/
namespace Rule30.Capture.Pair
open Ruler.Tapped.Flow

variable (f g : Bits) (a b : Bool)

def Hit (m : Nat) := f m 0=a ∧ f m 1=b
instance (m : Nat) : Decidable (Hit f a b m) := by unfold Hit;infer_instance

def address := dial f [a,b] 2

theorem match_iff (q : Digital f) (m : Nat) :
    Hit f a b m ↔ m%4=address f a b := by
  have lt : address f a b < 4 := small f [a,b] 2
  have p := q.prefix_mod m (address f a b) 2
  rw [show 2^2=4 by decide,Nat.mod_eq_of_lt lt] at p
  have u : f (address f a b) 0=a := q.reads [a,b] 2 0 (by decide)
  have v : f (address f a b) 1=b := q.reads [a,b] 2 1 (by decide)
  rw [←p]
  constructor
  · intro h i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact h.1.trans u.symm
    exact h.2.trans v.symm
  intro h
  exact ⟨(h 0 (by decide)).trans u,(h 1 (by decide)).trans v⟩

def delta (m : Nat) := g m 2 ^^ g (m+1) 2

private def majority (x y z : Bool) := if x=y then x else z

private def exceptionAt (x y z : Bool) :=
  let v := majority x y z
  if x≠v then 0 else if y≠v then 1 else if z≠v then 2 else 3

def bias := majority (delta g 0) (delta g 1) (delta g 2)
def rare := exceptionAt (delta g 0) (delta g 1) (delta g 2)
def lag := (rare g+4-address f a b)%4

private theorem four : ∀ a b c d : Bool,
    let i := exceptionAt (a ^^ b) (b ^^ c) (c ^^ d)
    let v := majority (a ^^ b) (b ^^ c) (c ^^ d)
    i<4 ∧ (a ^^ b)=(v ^^ decide (0=i)) ∧ (b ^^ c)=(v ^^ decide (1=i)) ∧
      (c ^^ d)=(v ^^ decide (2=i)) ∧ (d ^^ !a)=(v ^^ decide (3=i)) := by
  decide +kernel

theorem rare_lt : rare g<4 := (four (g 0 2) (g 1 2) (g 2 2) (g 3 2)).1

theorem sparse (q : Digital g) (m : Nat) :
    delta g m=(bias g ^^ decide (m%4=rare g)) := by
  have p := (four (g 0 2) (g 1 2) (g 2 2) (g 3 2)).2
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases lt : m<4
    · rw [Nat.mod_eq_of_lt lt]
      rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl|rfl
      · exact p.1
      · exact p.2.1
      · exact p.2.2.1
      rw [delta,show g (3+1) 2= !g 0 2 from q 2 0]
      exact p.2.2.2
    obtain ⟨r,rfl⟩ : ∃ r,m=r+4 := ⟨m-4,by omega⟩
    have e : delta g (r+4)=delta g r := by
      rw [delta,delta,show r+4+1=r+1+4 by omega,
        show g (r+4) 2= !g r 2 from q 2 r,
        show g (r+1+4) 2= !g (r+1) 2 from q 2 (r+1)]
      cases g r 2 <;> cases g (r+1) 2 <;> rfl
    rw [e,ih r (by omega),show (r+4)%4=r%4 by omega]

theorem gate (p : Digital f) (q : Digital g) (m : Nat) :
    delta g (m+lag f g a b)=(bias g ^^ decide (Hit f a b m)) := by
  rw [sparse g q]
  have e : (m+lag f g a b)%4=rare g ↔ Hit f a b m := by
    rw [match_iff f a b p,lag]
    have u := rare_lt g
    have v : address f a b<4 := small f [a,b] 2
    omega
  rw [decide_eq_decide.mpr e]

def charge (n : Nat) := bias g && decide (n%2=1)
def load (s n : Nat) :=
  if g (s+lag f g a b) 2=charge g n then s else s+4

def Found (s n : Nat) := ∃ j<n, Hit f a b (s+j)

theorem initial (q : Digital g) (s n : Nat) :
    g (load f g a b s n+lag f g a b) 2=charge g n := by
  rw [load]
  split
  · assumption
  rename_i ne
  rw [Nat.add_right_comm,show g (s+lag f g a b+4) 2= !g (s+lag f g a b) 2 from q 2 _]
  rw [Bool.eq_not_of_ne ne,Bool.not_not]

theorem unchanged (p : Digital f) (s n : Nat) :
    ∀ m, ∀ i<2, f (load f g a b s n+m) i=f (s+m) i := by
  intro m
  rw [p.prefix_mod _ _ 2,load,show 2^2=4 by decide]
  split <;> omega

theorem rest (p : Digital f) (s n : Nat) :
    Found f a b (load f g a b s n) n ↔ Found f a b s n := by
  unfold Found Hit
  simp only [unchanged f g a b p s n _ 0 (by decide),
    unchanged f g a b p s n _ 1 (by decide)]

private theorem charge_next (m : Nat) : charge g (m+1)=(charge g m ^^ bias g) := by
  have e : decide ((m+1)%2=1)= !decide (m%2=1) := by
    apply Bool.eq_iff_iff.mpr;simp;omega
  rw [charge,charge,e]
  cases bias g <;> cases decide (m%2=1) <;> rfl

def signal (s n : Nat) :=
  g (s+lag f g a b+n) 2 ^^ g (s+lag f g a b) 2 ^^ charge g n

theorem accumulates (p : Digital f) (q : Digital g) (s n : Nat) :
    signal f g a b s (n+1)=(signal f g a b s n ^^ decide (Hit f a b (s+n))) := by
  have v := gate f g a b p q (s+n)
  rw [delta,show s+n+lag f g a b=s+lag f g a b+n by omega] at v
  rw [signal,signal,← Nat.add_assoc,charge_next]
  exact (show ∀ x y z a b c : Bool, (x ^^ y)=(b ^^ c) →
    (y ^^ z ^^ (a ^^ b))=(x ^^ z ^^ a ^^ c) by decide) _ _ _ _ _ _ v

theorem result (p : Digital f) (q : Digital g) (s n : Nat) (le : n≤4) :
    signal f g a b s n=true ↔ Found f a b s n := by
  induction n with
  | zero => simp [signal,charge,Found]
  | succ n ih =>
    have h := ih (by omega)
    rw [accumulates _ _ _ _ p q]
    have or : Found f a b s (n+1) ↔ Found f a b s n ∨ Hit f a b (s+n) := by
      constructor
      · rintro ⟨i,lt,z⟩
        by_cases e : i=n
        · exact .inr (e ▸ z)
        exact .inl ⟨i,by omega,z⟩
      rintro (⟨i,lt,z⟩|z)
      · exact ⟨i,by omega,z⟩
      exact ⟨n,by omega,z⟩
    rw [or]
    by_cases y : Hit f a b (s+n)
    · have no : signal f g a b s n≠true := by
        intro v
        obtain ⟨i,lt,t⟩ := h.mp v
        rw [match_iff _ _ _ p] at t y
        omega
      simp [y,no]
    simp [y,h]

theorem detector (p : Digital f) (q : Digital g) (s n : Nat) (le : n≤4) :
    g (load f g a b s n+lag f g a b+n) 2=true ↔ Found f a b s n := by
  have v := result f g a b p q (load f g a b s n) n le
  rw [signal,initial _ _ _ _ q,rest _ _ _ _ p] at v
  simpa using v

end Rule30.Capture.Pair
