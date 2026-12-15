import Rule30.CompassBellApertureSevenShoreWave

namespace Rule30.Watched.Control.Seven.Edge.Shore

def Set (s : Row) (n m : Nat) := Gap s (-2*↑n) (2*↑m+3)

variable {s : Row} {n m : Nat}

theorem Set.reach (h : Set s n m) (k : Nat) (a : k≤n) (b : k≤m) :
    Gap (run s (2*k)) (-2*↑n+2*↑k) (2*↑m+3-2*↑k) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have g := (ih (by omega) (by omega)).cross (by omega)
    rw [←run_add] at g
    rw [Nat.mul_succ,show -2*↑n+2*↑(k+1:Nat)= -2*↑n+2*↑k+2 by omega,
      show 2*(↑m:Int)+3-2*↑(k+1:Nat)=2*↑m+3-2*↑k-2 by omega]
    exact g

def pending (s : Row) := s 1=false ∧ s 2=false ∧ s 3=false

theorem Set.waiting (h : Set s n m) {t : Nat} (a : t<2*n) (b : t<2*m) :
    pending (run s t) := by
  have g := h.reach (t/2) (by omega) (by omega)
  obtain p|p : t=2*(t/2) ∨ t=2*(t/2)+1 := by omega
  · rw [p]
    exact ⟨g.empty _ (by omega) (by omega),g.empty _ (by omega) (by omega),
      g.empty _ (by omega) (by omega)⟩
  rw [p,run]
  exact ⟨g.blank _ (by omega) (by omega),g.blank _ (by omega) (by omega),
    g.blank _ (by omega) (by omega)⟩

theorem pending.silent (h : pending s) : ¬detector.fires s := by
  intro q
  exact Bool.false_ne_true (h.2.2.symm.trans ((signal _).mp q).2.2)

theorem Set.first (h : Set s n m) (u : m≤n) :
    detector.fires (run s (2*m)) ∧ ∀ t<2*m,pending (run s t) := by
  have g := h.reach m u (Nat.le_refl _)
  rw [show 2*↑m+3-2*↑m=(3:Int) by omega] at g
  exact ⟨(signal _).mpr ⟨g.empty _ (by omega) (by omega),g.empty _ (by omega) (by omega),
    g.right⟩,fun t l => h.waiting (by omega) l⟩

theorem lock (g : Gap s 0 b) (l : 4<b) : ¬detector.eventually s := by
  rintro ⟨t,v⟩
  obtain ⟨x,y,z⟩ := (signal _).mp v
  cases t with
  | zero => exact Bool.false_ne_true ((g.empty 3 (by omega) (by omega)).symm.trans z)
  | succ t =>
    cases t with
    | zero =>
      have d : step s 1=true := by
        rw [step,g.left _ (by decide),g.empty _ (by omega) (by omega),
          g.empty _ (by omega) (by omega)];rfl
      exact Bool.false_ne_true (x.symm.trans d)
    | succ t =>
      rw [show t+1+1=2+t by omega,run_add] at y
      have p := (g.left.grow g.even (fun i h k => g.empty i h (by omega))).forever
        (by decide) t 2 (by decide)
      exact Bool.false_ne_true (y.symm.trans p)

theorem Set.safe (h : Set s n m) (u : n<m) : ¬detector.eventually s := by
  have g := h.reach n (Nat.le_refl _) (by omega)
  rw [show -2*↑n+2*↑n=(0:Int) by omega] at g
  rintro ⟨t,q⟩
  by_cases e : t<2*n
  · exact (h.waiting e (by omega)).silent q
  exact lock g (by omega) ⟨t-2*n,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact q⟩

theorem Set.test (h : Set s n m) : detector.eventually s ↔ m≤n :=
  ⟨fun g => Nat.le_of_not_lt (fun u => h.safe u g),fun u => ⟨_,(h.first u).1⟩⟩

def pair (n m : Nat) : Row := fun i =>
  if i≤ -2*↑n then stripe i else decide (i=2*↑m+3)

theorem prepared (n m : Nat) : Set (pair n m) n m := by
  refine ⟨by omega,fun i u => if_pos u,?_,?_⟩
  · intro i l u
    simp [pair,show ¬i≤ -2*↑n by omega,show i≠2*↑m+3 by omega]
  simp [pair,show ¬2*(↑m:Int)+3≤ -2*↑n by omega]

end Rule30.Watched.Control.Seven.Edge.Shore
