import Rule30.WatchHeadCanalDockInput

/-! Each earlier phase-one command reads a zero. There is
one genuine nonempty append before all the marked trials. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)
open Age.Writes (prog goal)

theorem passes (j : Nat) (v : Word) :
    let s := Age.Writes.last (zeros (2*j)++v)
    iterateSource CTS.next s (2*j)=Age.Writes.last v ∧ Age.Writes.count s (2*j)=0 ∧
    ∀ i<2*j, ¬goal.marked (iterateSource CTS.next s i) := by
  induction j with
  | zero => exact ⟨rfl,rfl,fun _ h => by omega⟩
  | succ j ih =>
    intro s
    have e : s=Age.Writes.last (false::false::(zeros (2*j)++v)) := by
      simp [s,zeros,show 2*(j+1)=2*j+1+1 by omega,List.replicate_succ]
    rw [e,show 2*(j+1)=2*j+1+1 by omega]
    have q : CTS.next (CTS.next (Age.Writes.last (false::false::(zeros (2*j)++v))))=
        Age.Writes.last (zeros (2*j)++v) := by simp [Age.Writes.last,CTS.next];rfl
    refine ⟨by rw [iterateSource,iterateSource,q];exact ih.1,?_,?_⟩
    · rw [Age.Writes.count,Age.Writes.count,q,ih.2.1];rfl
    intro i l
    cases i with
    | zero => exact fun g => Bool.false_ne_true (Option.some.inj g.2)
    | succ i =>
      cases i with
      | zero => exact fun g => Bool.false_ne_true (Option.some.inj g.2)
      | succ i =>
        rw [iterateSource,iterateSource,q]
        exact ih.2.2 i (by omega)

theorem consume (j : Nat) (v : Word) :
    let s := CTS.initial prog (prior j++v)
    iterateSource CTS.next s (2*j+1)=Age.Writes.last (v++[false]) ∧
    Age.Writes.count s (2*j+1)=1 ∧
    ∀ i<2*j+1, ¬goal.marked (iterateSource CTS.next s i) := by
  intro s
  have q : CTS.next s=Age.Writes.last (zeros (2*j)++(v++[false])) := by
    simp [s,CTS.initial,prior,CTS.next,List.append_assoc,Age.Writes.last,prog];rfl
  obtain ⟨a,b,c⟩ := passes j (v++[false])
  refine ⟨by rw [iterateSource,q,a],by rw [Age.Writes.count,q,b];rfl,?_⟩
  intro i h
  cases i with
  | zero => exact fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
  | succ i => rw [iterateSource,q];exact c i (by omega)

variable (n : Nat) {w : Word} {j : Nat}

theorem history (h : Grid.ready w j) (l : j<w.length) :
    let s := source n w
    let k := 2*j+1
    let z := iterateSource CTS.next s k
    z.phase=goal.mark ∧ z.tape.head?=w[j]? ∧ Age.Writes.count s k=1 ∧
      ∀ i<k, ¬goal.marked (iterateSource CTS.next s i) := by
  obtain ⟨b,v,p,g⟩ := splitAt n h l
  obtain ⟨e,r,t⟩ := consume j (b::v)
  dsimp only [source]
  rw [g,e,p]
  exact ⟨rfl,rfl,r,t⟩

theorem now (h : Grid.ready w j) (l : j<w.length) :
    goal.marked (iterateSource CTS.next (source n w) (2*j+1)) ↔ w[j]?=some true := by
  obtain ⟨p,g,_⟩ := history n h l
  exact ⟨fun e => g.symm.trans e.2,fun e => ⟨p,g.trans e⟩⟩

private theorem noOne (s : CTS.Config prog) (i : Nat) (q : true∉s.tape) :
    ¬goal.marked (iterateSource CTS.next s i) := by
  induction i generalizing s with
  | zero => exact fun r => q (List.mem_of_mem_head? r.2)
  | succ i ih =>
    apply ih
    rw [CTS.next]
    split
    · exact q
    rename_i a v t
    simp [t] at q
    cases a <;> simp_all

theorem absent (h : true∉w) : ¬marked n w := by
  have blank (x : Word) (p : true∉x) : true∉data false x := by
    induction x with
    | nil => simp [data]
    | cons b x ih =>
      cases b
      · simp [data,ih (by simpa using p)]
      simp at p
  rintro ⟨i,g⟩
  cases w with
  | nil => exact noOne _ _ (by simp [source,CTS.initial,input,data,zeros]) g
  | cons b w =>
    cases i with
    | zero => exact (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
    | succ i =>
      rw [iterateSource] at g
      apply noOne _ _ _ g
      cases b
      · simp [source,CTS.initial,input,data,CTS.next,goal,prog,zeros,blank w (by simpa using h)]
      simp at h

theorem answer (w : Word) : marked n w ↔ true∈w := by
  constructor
  · exact fun p => Classical.byContradiction fun e => absent n e p
  intro h
  obtain ⟨j,e⟩ := (Grid.occurs w).mp h
  exact ⟨_,(now n (Grid.readyAt e) e.hit.2).mpr e.hit.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
