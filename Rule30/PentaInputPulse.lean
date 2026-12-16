import Rule30.PentaInputArrival

/-! The wire contains no timer or hold logic. Launch is the only
timed operation. No bit is retained at site 179 in this wire. -/
namespace Rule30.Penta.Slant.Difference.Input.Listen
set_option Elab.async false

def pulse (l : Line) (a : Bits) : Film
  | 0 => fun _ => false
  | t+1 => fun i =>
    l.push a (t+1) i || (decide (i≤179) && pulse l a t (i-1))

def received (l : Line) (a : Bits) : Bits := fun t => pulse l a t 179
def runLine (l : Line) (a : Bits) : Film := field (received l a)

def Flying (l : Line) (k t : Nat) (i : Int) :=
  l.send k≤t ∧ t≤l.land k ∧ i=179+↑t-↑(l.land k)

variable (l : Line) (a : Bits) {k j t : Nat} {i : Int}

theorem travel (k t : Nat) (i : Int) :
    Flying l k (t+1) i ↔
      (t+1=l.send k ∧ i=l.source k) ∨ (i≤179 ∧ Flying l k t (i-1)) := by
  unfold Flying Line.source Line.send Line.land
  omega

theorem carries (t : Nat) (i : Int) :
    pulse l a t i=true ↔ ∃k,a k=true ∧ Flying l k t i := by
  induction t generalizing i with
  | zero => simp [pulse,Flying,Line.send]
  | succ t ih =>
    simp only [pulse,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Line.pushes,ih,travel]
    constructor
    · rintro (⟨k,b,e⟩|⟨g,k,b,u⟩)
      · exact ⟨k,b,Or.inl e⟩
      exact ⟨k,b,Or.inr ⟨g,u⟩⟩
    rintro ⟨k,b,e|⟨g,u⟩⟩
    · exact Or.inl ⟨k,b,e⟩
    exact Or.inr ⟨g,k,b,u⟩

theorem segment (h : Flying l k t i) : l.Live k t i := by
  unfold Flying at h
  have := l.distance k
  unfold Line.Live Line.position;omega

theorem literal (h : Flying l k t i) : pulse l a t i=a k := by
  apply Bool.eq_iff_iff.mpr
  rw [carries]
  constructor
  · rintro ⟨u,b,v⟩
    rwa [l.onePlace (segment l v) (segment l h)] at b
  exact fun b => ⟨k,b,h⟩

theorem flight (k t : Nat) (h : l.send k≤t) (e : t≤l.land k) :
    pulse l a t (l.source k+↑(t-l.send k))=a k :=
  literal _ _ ⟨h,e,by have := l.distance k;omega⟩

theorem fixed (k : Nat) : received l a (l.land k)=a k :=
  literal _ _ ⟨Nat.le_of_lt (l.distance k).2.1,Nat.le_refl _,by omega⟩

theorem fresh (t : Nat) :
    received l a t=true ↔ ∃k,a k=true ∧ t=l.land k := by
  rw [received,carries]
  constructor
  · rintro ⟨j,y,h⟩
    exact ⟨j,y,by unfold Flying at h;omega⟩
  rintro ⟨j,y,rfl⟩
  exact ⟨j,y,Nat.le_of_lt (l.distance j).2.1,Nat.le_refl _,by omega⟩

theorem delivered : alarm (runLine l a) ↔ ∃k,a k=true := by
  rw [runLine,exact]
  constructor
  · rintro ⟨u,_,h⟩
    obtain ⟨k,b,_⟩ := (fresh _ _ u).mp h
    exact ⟨k,b⟩
  rintro ⟨j,b⟩
  exact ⟨l.land j,by have := l.distance j;omega,(fixed _ _ _).trans b⟩

theorem arrives (h : firstHigh a k) : FirstWire (received l a) (l.land k) := by
  refine ⟨by have := l.distance k;omega,(fixed _ _ _).trans h.1,?_⟩
  intro u _ b
  cases e : received l a u
  · rfl
  obtain ⟨j,w,rfl⟩ := (fresh _ _ u).mp e
  have z : j<k := by
    by_cases v : k<j
    · have := l.train v;omega
    by_cases f : j=k
    · subst j;omega
    omega
  rw [h.2 _ z] at w;contradiction

theorem timing (h : firstHigh a k) :
    firstEnd (runLine l a) (l.admit k+1224) :=
  (arrives _ _ h).first

end Rule30.Penta.Slant.Difference.Input.Listen
