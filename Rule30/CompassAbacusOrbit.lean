import Rule30.CompassAbacusPass

/-!
Correctness on every individual pop. At the first source stop the
only exceptional tape is a single one in the last phase. Its next
transition produces the absorbing empty tape at phase zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

def snapshot (p : Program) (s : State) :=
  here p (phase p s.pc 0) (tape p (amount s))

def terminal (p : Program) := here p (period p-1) [true]
def empty (p : Program) := here p 0 []

def input (p : Program) (s : State) :=
  zeros (phase p s.pc 0) ++ tape p (amount s)

def initial (p : Program) (s : State) := CTS.initial (compile p) (input p s)

theorem size (p : Program) (n : Nat) : (tape p n).length=n*lap p+2 := by
  have h := lap_min p
  have d : (datum p).length=lap p := by simp [datum,zeros];omega
  rw [tape,List.length_append,span,d]
  rfl

theorem entry (p : Program) (s : State) :
    Segment (initial p s) (snapshot p s) (phase p s.pc 0) := by
  have a := skip p 0 (phase p s.pc 0) (tape p (amount s))
  rw [List.append_nil,Nat.zero_add,zeros,List.length_replicate] at a
  simpa [initial,CTS.initial,input,zeros,snapshot,here] using a

theorem Acts.all {p : Program} {i j : Nat} {u v : Word} (a : Acts p i u j v) :
    Segment (here p i u) (here p j v) u.length := by
  simpa only [List.nil_append,List.append_nil] using a []

theorem advance (p : Program) (s : State) (h : ¬stopped p s) :
    ∃ k, 0<k ∧ Segment (snapshot p s) (snapshot p (step p s)) k := by
  obtain ⟨u,v⟩ := Op.correct (fetch p s.pc) s h
  have a := (firstPass p s.pc (amount s)).all.join (secondPass p _ _ h).all
  rw [dest,u,v] at a
  exact ⟨_,by rw [size];omega,a⟩

theorem drain (p : Program) (s : State) (h : stopped p s) :
    ∃ k, 0<k ∧ Segment (snapshot p s) (terminal p) k := by
  change fetch p s.pc=.stop at h
  have a := (firstPass p s.pc (amount s)).all
  rw [middle,trailer,if_pos h,h,Op.payload,copies,List.nil_append] at a
  let q := phase p s.pc (amount s%6)
  have f : q+8≤period p := room p _ _ (by omega)
  have b := skip p (q+2) (period p-(q+3)) [true]
  rw [List.append_nil,show q+2+(period p-(q+3))=period p-1 by omega] at b
  have z := a.join b
  exact ⟨_,by rw [size];omega,z⟩

theorem terminalSignal (p : Program) : signal (terminal p) := by
  have l := period_pos p
  refine ⟨?_,rfl⟩
  change (period p-1)%period p+1=period p
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem exhaust (p : Program) : CTS.next (terminal p)=empty p := by
  have l := period_pos p
  rw [terminal,stepBit,Nat.mod_eq_of_lt (by omega : period p-1<period p),
    reserved,show period p-1+1=period p by omega]
  simpa only [Nat.zero_add] using hereAdd p 0 []

theorem forever (p : Program) (k : Nat) : walk (empty p) k=empty p := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem fromStop (p : Program) (s : State) (h : Halts (step p) (stopped p) s) :
    ∃ t, Segment (initial p s) (terminal p) t := by
  suffices ∃ t, Segment (snapshot p s) (terminal p) t by
    obtain ⟨t,f⟩ := this
    exact ⟨_,(entry p s).join f⟩
  obtain ⟨n,h⟩ := h
  induction n generalizing s with
  | zero => obtain ⟨k,_,g⟩ := drain p s h;exact ⟨k,g⟩
  | succ n ih =>
    by_cases m : stopped p s
    · obtain ⟨k,_,g⟩ := drain p s m
      exact ⟨k,g⟩
    obtain ⟨k,_,g⟩ := advance p s m
    obtain ⟨t,f⟩ := ih _ h
    exact ⟨_,g.join f⟩

theorem noStop (p : Program) (s : State) (h : ¬Halts (step p) (stopped p) s)
    (t : Nat) : quiet (walk (initial p s) t) := by
  have l : ∀ s n, ¬Halts (step p) (stopped p) s → quiet (walk (snapshot p s) n) := by
    intro s n
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      intro m
      obtain ⟨k,d,a⟩ := advance p s (fun y => m ⟨0,y⟩)
      by_cases b : n<k
      · exact a.safe n b
      rw [show n=k+(n-k) by omega,walkAdd,a.reach]
      apply ih _ (by omega)
      rintro ⟨j,y⟩
      exact m ⟨j+1,y⟩
  have g := entry p s
  by_cases b : t<phase p s.pc 0
  · exact g.safe _ b
  rw [show t=phase p s.pc 0+(t-phase p s.pc 0) by omega,walkAdd,g.reach]
  exact l _ _ h


abbrev trace (p : Program) (s : State) := walk (initial p s)

theorem certify (p : Program) (s : State) (t : Nat)
    (h : ¬quiet (trace p s t)) : Halts (step p) (stopped p) s := by
  apply Classical.byContradiction
  intro g
  exact h (noStop p s g t)

theorem exhaustion (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔ Halts CTS.next CTS.halted (initial p s) := by
  constructor
  · intro h
    obtain ⟨t,g⟩ := fromStop p s h
    refine ⟨t+1,?_⟩
    change CTS.halted (walk (initial p s) (t+1))
    rw [walkAdd,g.reach,show walk (terminal p) 1=empty p from exhaust p]
    rfl
  rintro ⟨t,g⟩
  exact certify p s t (fun a => a.1 g)

theorem singleton (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔ ∃ t, (trace p s t).tape=[true] := by
  constructor
  · intro h
    obtain ⟨t,g⟩ := fromStop p s h
    exact ⟨t,by rw [trace,g.reach];rfl⟩
  rintro ⟨t,g⟩
  exact certify p s t (fun a => a.2.1 g)

theorem marked (p : Program) (s : State) :
    Halts (step p) (stopped p) s ↔ ∃ t, signal (trace p s t) := by
  constructor
  · intro h
    obtain ⟨t,g⟩ := fromStop p s h
    exact ⟨t,by rw [trace,g.reach];exact terminalSignal p⟩
  rintro ⟨t,g⟩
  exact certify p s t (fun a => a.2.2 g)

theorem cut (p : Program) (s : State) (k : Nat)
    (g : Segment (initial p s) (terminal p) k) (t : Nat) :
    (t<k ∧ quiet (trace p s t)) ∨
    (t=k ∧ trace p s t=terminal p) ∨
    (k<t ∧ trace p s t=empty p) := by
  rcases Nat.lt_trichotomy t k with h|h|h
  · exact .inl ⟨h,g.safe t h⟩
  · exact .inr (.inl ⟨h,by subst t;exact g.reach⟩)
  refine .inr (.inr ⟨h,?_⟩)
  rw [trace,show t=k+(1+(t-k-1)) by omega,walkAdd,g.reach,walkAdd,
    show walk (terminal p) 1=empty p from exhaust p,forever]

theorem identify (p : Program) (s : State) (t : Nat)
    (h : signal (trace p s t) ∨ (trace p s t).tape=[true]) :
    Segment (initial p s) (terminal p) t := by
  have m := certify p s t (fun a => h.elim a.2.2 a.2.1)
  obtain ⟨k,g⟩ := fromStop p s m
  rcases cut p s k g t with ⟨_,b⟩|⟨rfl,_⟩|⟨_,b⟩
  · exact False.elim (h.elim b.2.2 b.2.1)
  · exact g
  rw [b] at h
  simp [signal,empty,here] at h


theorem phaseCount (p : Program) (s : State) (k : Nat)
    (g : Segment (initial p s) (terminal p) k) (j : Nat) (l : j≤k) :
    (trace p s j).phase.val=j%period p := by
  induction j with
  | zero =>
    exact (Nat.zero_mod _).symm
  | succ j ih =>
    have f := (g.safe j l).1
    have e := ih (by omega)
    unfold trace at *
    rw [walkAdd]
    generalize walk (initial p s) j = c at *
    obtain ⟨i,_|⟨b,u⟩⟩ := c
    · exact False.elim (f rfl)
    change (i.val+1)%period p=(j+1)%period p
    change i.val=j%period p at e
    rw [e,Nat.mod_add_mod]

theorem normalized (p : Program) (s : State) (k : Nat)
    (g : Segment (initial p s) (terminal p) k) :
    period p ∣ k+1 := by
  have f := phaseCount p s k g k (Nat.le_refl _)
  rw [trace,g.reach] at f
  apply Nat.dvd_of_mod_eq_zero
  rw [←Nat.mod_add_mod,←f,(terminalSignal p).1,Nat.mod_self]

end Rule30.Rotor.Front.Pair.Compass.Abacus
