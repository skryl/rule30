import Rule30.WatchHeadCanalBetweenRows

/-! Two single-site clocks force every hidden cell of one Canal link.
Once the interior has settled, the endpoint traces keep it fixed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between

variable {x y : Row} {d : Int} {T t i : Nat}

private theorem tick (t i : Nat) :
    localRule (ground t (i+2)) (ground t (i+1)) (ground t i)=ground (t+1) (i+1) := by
  have v : ground t (i+2)=
      localRule (ground (t+1) (i+1)) (ground t (i+1)) (ground t i) := by
    rw [ground,back t (i+1)]
    rfl
  rw [v]
  cases ground (t+1) (i+1) <;> cases ground t (i+1) <;> cases ground t i <;> rfl

def Marks (x : Row) (d : Int) (T : Nat) :=
  ∀ t≤T,run x t d=clock t ∧ run x t (d-41)=clock (t+1)

theorem Marks.seen (m : Marks x d T) (h : 65≤T) : Seen x d :=
  ⟨fun t l => (m t (by omega)).1, fun t l => (m t (by omega)).2⟩

theorem Marks.settled (m : Marks x d T) (h : 65≤T) (l : 12≤t) (u : t≤T)
    (a : i≤41) : run x t (d-↑i)=ground t i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    by_cases z : i=0
    · subst i
      rw [Int.natCast_zero,Int.sub_zero]
      exact (m (t+1) u).1
    by_cases w : i=41
    · subst i
      rw [ground,show 41=0+41 by decide,skew]
      exact (m (t+1) u).2
    have k : i<41 := by omega
    cases i with
    | zero => contradiction
    | succ i =>
      by_cases q : t+1=12
      · rw [q,show d-↑(i+1:Nat)=d-↑i-1 by omega]
        exact (m.seen h).inside (by omega)
      have f (j : Nat) (g : j≤41) := ih (i:=j) (by omega) (by omega) g
      rw [run,Rule30.step,show d-↑(i+1:Nat)-1=d-↑(i+2:Nat) by omega,
        show d-↑(i+1:Nat)+1=d-↑i by omega,f (i+2) (by omega),f (i+1) (by omega),f i (by omega),tick]

def Clocks (x : Row) (d : Int) (p T : Nat) :=
  ∀ t≤T,run x t d=clock (t+p) ∧ run x t (d-41)=clock (t+p+1)

variable {p : Nat}

theorem Clocks.settled (m : Clocks x d p T) (h : 77≤T) (l : 24≤t) (u : t≤T)
    (a : i≤41) : run x t (d-↑i)=ground (t+p) i := by
  let q := (13-p%13)%13
  have small : q≤12 := by unfold q;omega
  have z : (q+p)%13=0 := by unfold q;omega
  have e : Marks (run x q) d (T-q) := by
    intro v r
    rw [←run_add]
    have f := m (q+v) (by omega)
    simp only [clock,show (q+v+p)%13=v%13 by omega,
      show (q+v+p+1)%13=(v+1)%13 by omega] at f ⊢
    exact f
  have g := e.settled (by omega) (t:=t-q) (by omega) (by omega) a
  rwa [←run_add,show q+(t-q)=t by omega,ground,field,
    show (t-q)%13=(t+p)%13 by omega] at g

def Strip (x : Row) (d : Int) (p T n : Nat) :=
  ∀ k≤n, ∀ t≤T,run x t (d-41*↑k)=clock (t+p+k)

variable {k n : Nat}

theorem Strip.link (m : Strip x d p T n) (b : k<n) :
    Clocks x (d-41*↑k) (p+k) T := by
  intro v e
  rw [show d-41*↑k-41=d-41*↑(k+1:Nat) by omega,
    m k (by omega) v e,m (k+1) b v e,show v+(p+k)=v+p+k by omega,show v+p+(k+1)=v+p+k+1 by omega]
  exact ⟨rfl,rfl⟩

/-- Even a variable-size strip can hold no independent interior
label while all its station columns follow the prescribed trace. -/
theorem Strip.rigid (m : Strip x d p T n) (v : Strip y d p T n)
    (h : 77≤T) (l : 24≤t) (u : t≤T) (b : k<n) (a : i≤41) :
    run x t (d-41*↑k-↑i)=run y t (d-41*↑k-↑i) :=
  ((m.link b).settled h l u a).trans ((v.link b).settled h l u a).symm

private theorem pulse (s : Nat) (h : clock s=false) :
    ground s 1=clock (s+1) := by
  have a : ∀ i : Fin 13,clock i.val=false → ground i.val 1=clock (i.val+1) := by decide +kernel
  have q := a ⟨s%13,by omega⟩
  simp only [clock,ground,field,Nat.mod_mod,show (s%13+1)%13=(s+1)%13 by omega] at q
  exact q h

/-- As a consequence even the unobserved neighbor to the east is
forced low during every interior low of the eastern clock. -/
theorem Clocks.quiet (m : Clocks x d p T) (h : 77≤T) (l : 24≤t) (u : t<T) :
    ¬hit (run x t) d := by
  rintro ⟨a,b⟩
  have q := (m (t+1) u).1
  have c := (m t (by omega)).1.symm.trans a
  have r := m.settled h l (by omega) (i:=1) (by decide)
  rw [pulse _ c,Int.natCast_one] at r
  rw [run,Rule30.step,a,b,r,localRule,show t+1+p=t+p+1 by omega] at q
  cases e : clock (t+p+1) <;> simp [e] at q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
