import Rule30.TwoFiveLatchMarker

/-!
A physical once-only alarm. Its word is present as the final literal
of the first passing clause is about to be consumed. Legal operations
preserve an already won state, produce no false positives, and expose
exactly one pulse on the transition into the won state.
-/
namespace Rule30.Two.Feedback.Five.Latch.Once
open Recurrent Marker

def pulse := Kind.first.seen
def valid (s : State) := s=0 ∨ s=3 ∨ s=4
def hits (x : Row) (n : Nat) := ∃ t, t<n ∧ pulse x t

structure Tracks (d : Device) : Prop where
  legal : ∀ {s}, valid s → valid (d.action s)
  keeps : d.action 0=0
  detects : ∀ {x y : Row} {s}, valid s → d.Live x y s →
    (hits x (13*d.cost) ↔ s≠0 ∧ d.action s=0)
  unique : ∀ {x y : Row} {s i j}, valid s → d.Live x y s →
    i<13*d.cost → j<13*d.cost → pulse x i → pulse x j → i=j

theorem split (x : Row) (m n : Nat) :
    hits x (13*(m+n)) ↔ hits x (13*m) ∨ hits (frame x m) (13*n) := by
  rw [Nat.mul_add]
  constructor
  · rintro ⟨t,l,g⟩
    by_cases u : t<13*m
    · exact .inl ⟨_,u,g⟩
    refine .inr ⟨t-13*m,by omega,?_⟩
    apply (Kind.first.advance _ _ _).mp
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt u)]
  rintro (⟨t,l,g⟩|⟨t,l,g⟩)
  · exact ⟨t,by omega,g⟩
  exact ⟨13*m+t,by omega,(Kind.first.advance _ _ _).mpr g⟩

theorem Tracks.join {d e : Device} (a : Tracks d) (b : Tracks e) : Tracks (d.seq e) := by
  refine ⟨fun h => b.legal (a.legal h),by rw [Device.apply_seq,a.keeps,b.keeps],?_,?_⟩
  · intro x y s l h
    obtain ⟨u,v⟩ := h.split
    rw [Device.cost_seq,split,a.detects l u,b.detects (a.legal l) v,Device.apply_seq]
    by_cases f : s=0
    · rw [f,a.keeps];simp
    by_cases g : d.action s=0
    · rw [g,b.keeps];simp [f]
    simp [g,f]
  intro x y s i j l h p q r z
  obtain ⟨u,v⟩ := h.split
  rw [Device.cost_seq,Nat.mul_add] at p q
  have left {t : Nat} (lt : t<13*d.cost) (g : pulse x t) : d.action s=0 :=
    ((a.detects l u).mp ⟨t,lt,g⟩).2
  have right {t : Nat} (lt : ¬t<13*d.cost) (g : pulse x t) :
      pulse (frame x d.cost) (t-13*d.cost) := by
    apply (Kind.first.advance _ _ _).mp
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt lt)]
  have off {t : Nat} (lt : ¬t<13*d.cost) (up : t<13*d.cost+13*e.cost)
      (g : pulse x t) : d.action s≠0 :=
    ((b.detects (a.legal l) v).mp ⟨_,by omega,right lt g⟩).1
  by_cases i0 : i<13*d.cost <;> by_cases j0 : j<13*d.cost
  · exact a.unique l u i0 j0 r z
  · exact False.elim (off j0 q z (left i0 r))
  · exact False.elim (off i0 p r (left j0 z))
  have k := b.unique (a.legal l) v (i:=i-13*d.cost) (j:=j-13*d.cost)
    (by omega) (by omega) (right i0 r) (right j0 z)
  omega

theorem skip : Tracks Device.skip := by
  refine ⟨fun h => h,rfl,?_,?_⟩
  · intro x y s _ _
    change hits x 0 ↔ s≠0 ∧ s=0
    simp [hits]
  intro x y s i j _ _ h
  exact False.elim (Nat.not_lt_zero i h)

private theorem entry (s : State) (a : Test) (l : valid s) :
    s≠0 ∧ a.action s=0 ↔ s=4 ∧ a=⟨true,true⟩ := by
  unfold valid at l
  rcases a with ⟨b,c⟩
  decide +revert +kernel

theorem test (a : Test) : Tracks a.gate := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s h
    change valid (a.action s)
    clear h
    unfold valid
    rcases a with ⟨b,c⟩
    decide +revert +kernel
  · change a.action 0=0
    rcases a with ⟨b,c⟩
    decide +revert +kernel
  · intro x y s l h
    change hits x 26 ↔ s≠0 ∧ a.action s=0
    rw [entry _ _ l]
    constructor
    · rintro ⟨t,m,g⟩
      exact ((Kind.first.exact h m).mp g).2
    exact fun z => ⟨0,by decide,(Kind.first.exact h (by decide)).mpr ⟨rfl,z⟩⟩
  intro x y s i j _ h p q r z
  exact ((Kind.first.exact h p).mp r).1.trans ((Kind.first.exact h q).mp z).1.symm

theorem tests (u : List Test) : Tracks (tape u) := by
  induction u with
  | nil => exact skip
  | cons a u ih => exact (test a).join ih

end Rule30.Two.Feedback.Five.Latch.Once
