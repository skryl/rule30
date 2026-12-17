import Rule30.BobbinLogicEnergyPulse

/-! One fixed appended controller for an unknown bounded initial FIFO.
Its own descendants can differ between runs. Nevertheless every
descendant of the original input is eventually gone on every run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below)
open Branch (Same)
set_option Elab.async false

def WithSuffix (x : State) (v : Tape) : State := ⟨x.write,x.ones++v⟩

def Closed (x : State) (s : Tape) (q : Digit) := x.write::act x.ones s=s++[q]

theorem path (x : State) (n : Nat) : ∃s : Tape,∃q,s.length=n ∧ Closed x s q := by
  induction n generalizing x with
  | zero => exact ⟨[],x.write,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,q,l,h⟩ := ih (turn x)
    refine ⟨x.write::s,q,by rw [List.length_cons,l],?_⟩
    rw [Closed,act,List.cons_append]
    exact congrArg (List.cons _) h

def Cleared (v : Tape) (x : State) (s : Tape) (q : Digit) :=
  Closed (WithSuffix x v) s q ∧ below x.ones s=[]

def Handled (n : Nat) (v : Tape) (x : State) :=
  ∃s : Tape,∃q,s.length≤n ∧ Cleared v x s q

variable {n m : Nat} {x : State} {v z s : Tape} {q : Digit}

theorem Cleared.actual (h : Cleared v x s q) :
    turns (WithSuffix x v) s.length=⟨q,below v (act x.ones s)⟩ := by
  change turns ⟨x.write,x.ones++v⟩ _=_
  rw [Scale.closes (p:=x.write) (a:=x.ones++v) h.1,Action.below.product,h.2,List.nil_append]

theorem Handled.kept (h : Handled n v x) (l : n≤m) (a : Same n z v) : Handled m z x := by
  obtain ⟨p,d,e,g,b⟩ := h
  refine ⟨p,d,Nat.le_trans e l,?_,b⟩
  unfold Closed WithSuffix at *
  dsimp only at g ⊢
  rw [Action.append] at g
  rw [Action.append,a.smaller (m:=p.length) e _ (Action.length ..),g]

theorem Cleared.continueRun (h : Cleared v x s q) (l : s.length≤n) :
    ∃u : Tape,∃r,u.length=n ∧ Cleared v x u r := by
  let w := (WithSuffix x v).ones
  obtain ⟨t,r,a,b⟩ := path ⟨q,below w s⟩ (n-s.length)
  refine ⟨s++t,r,by rw [List.length_append,a];omega,?_,?_⟩
  · rw [Closed,Action.extend,←List.cons_append,h.1,List.append_assoc,List.append_assoc]
    exact congrArg (List.append s) b
  rw [Action.below.append,h.2]
  exact (Drift.Sends.empty _).2

/-- Extend the existing controller for one more input while keeping
all of its actions through depth n. -/
theorem includeOne (n : Nat) (v : Tape) (x : State) (r : Digit) :
    ∃z u : Tape,n≤u.length ∧ Same n z v ∧ Cleared z x u r := by
  obtain ⟨s,q,l,h⟩ := path (WithSuffix x v) n
  obtain ⟨t,_,d⟩ := Recover.erase q (below x.ones s)
  obtain ⟨z,a,e⟩ := extend v (act x.ones s) (act (below x.ones s) (q::t)) (t++[r])
    (by rw [Action.length];simp)
  rw [Action.length,l] at a
  refine ⟨z,s++q::t,by simp [l],a,?_,?_⟩
  · unfold Closed WithSuffix at *
    dsimp only at h ⊢
    rw [Action.append] at h
    rw [Action.append,Action.extend x.ones,e,←List.cons_append,h]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [Action.below.append,d]

theorem finite (xs : List State) :
    ∃n v,∀x ∈ xs,Handled n v x := by
  induction xs with
  | nil => exact ⟨0,[],by simp⟩
  | cons x xs ih =>
    obtain ⟨n,v,p⟩ := ih
    obtain ⟨z,u,l,a,h⟩ := includeOne n v x 0
    refine ⟨u.length,z,?_⟩
    intro y e
    rcases List.mem_cons.mp e with rfl|b
    · exact ⟨u,0,Nat.le_refl _,h⟩
    exact (p y b).kept l a

def digits : Tape := [0,1,2,3,4]

def words : Nat → List Tape
  | 0 => [[]]
  | k+1 => []::digits.flatMap (fun i => (words k).map (i::·))

theorem contains (w : Tape) (k : Nat) (l : w.length≤k) : w ∈ words k := by
  induction k generalizing w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length=0)]
    exact List.mem_cons_self
  | succ k ih =>
    cases w with
    | nil => exact List.mem_cons_self
    | cons i w =>
      rw [words]
      have d (j : Digit) : j∈digits := by decide +revert
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,d i,
        List.mem_map.mpr ⟨w,ih w (Nat.le_of_succ_le_succ l),rfl⟩⟩)

/-- A single suffix is installed before the run. From one common
date onward all highs are descendants of that suffix, whatever the
initial cursor or word of at most L highs. -/
theorem takeover (L : Nat) :
    ∃n v,∀x : State,x.ones.length≤L → ∀m,n≤m →
      ∃s : Tape,∃q,s.length=m ∧ Cleared v x s q ∧
        turns (WithSuffix x v) m=⟨q,below v (act x.ones s)⟩ := by
  let xs := digits.flatMap (fun i => (words L).map (State.mk i))
  obtain ⟨n,v,p⟩ := finite xs
  refine ⟨n,v,?_⟩
  intro x l m a
  have d (j : Digit) : j∈digits := by decide +revert
  have g : x ∈ xs := List.mem_flatMap.mpr ⟨x.write,d _,List.mem_map.mpr
    ⟨x.ones,contains _ _ l,rfl⟩⟩
  obtain ⟨s,q,e,b⟩ := p x g
  obtain ⟨u,r,f,h⟩ := b.continueRun (Nat.le_trans e a)
  exact ⟨u,r,f,h,by rw [←f];exact h.actual⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
