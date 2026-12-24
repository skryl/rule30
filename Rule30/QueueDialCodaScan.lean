import Rule30.QueueDialCodaFeed

/-! A finite-state reader is initialized once at an arbitrary finite
offset. Accumulate whether any reported bit has ever been set since
that offset. A segment can thus be summarized by a finite function. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

structure Reader (α : Type) (n : Nat) where
  init : Fin n
  next : Fin n → α → Fin n
  alarm : Fin n → Bool

abbrev Cell (n : Nat) := Fin n × Bool

variable {α : Type} {c n : Nat} (F : Feed α c) (D : Reader α n)

def boot : Cell n := (D.init,false)

def act (a : α) (x : Cell n) : Cell n :=
  let q := D.next x.1 a
  (q,x.2 || D.alarm q)

def segment (s : Nat) : Nat → Cell n → Cell n
  | 0 => id
  | k+1 => fun x => act D (F.stream (s+k+1)) (segment s k x)

theorem join (s i j : Nat) (x : Cell n) :
    segment F D s (i+j) x=segment F D (s+i) j (segment F D s i x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,segment,segment]
    dsimp only
    rw [ih,Nat.add_assoc s i j]

theorem same (s t k : Nat) (g : ∀d,0<d → d≤k → F.stream (s+d)=F.stream (t+d)) :
    segment F D s k=segment F D t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segment,segment,ih (fun d l h => g d l (by omega))]
    funext x
    rw [Nat.add_assoc,Nat.add_assoc,g (k+1) (by omega) (by omega)]

def now (start : Nat) : Nat → Cell n
  | 0 => if start=0 then act D (F.stream 0) (boot D) else boot D
  | s+1 => if start≤s+1 then act D (F.stream (s+1)) (now start s) else boot D

def fires (start : Nat) := ∃s,start≤s ∧ D.alarm (now F D start s).1=true

theorem hit (start t : Nat) :
    (now F D start t).2=true ↔
      ∃s,start≤s ∧ s≤t ∧ D.alarm (now F D start s).1=true := by
  induction t with
  | zero =>
    by_cases e : start=0
    · subst start;simp [now,act,boot]
    rw [now,if_neg e]
    exact iff_of_false (by simp [boot]) (by rintro ⟨s,a,b,_⟩;omega)
  | succ t ih =>
    by_cases e : start≤t+1
    · have q : (now F D start (t+1)).2=true ↔
          (now F D start t).2=true ∨ D.alarm (now F D start (t+1)).1=true := by
        simp only [now,if_pos e,act,Bool.or_eq_true]
      rw [q,ih]
      constructor
      · rintro (⟨s,a,b,y⟩|y)
        · exact ⟨s,a,by omega,y⟩
        exact ⟨_,e,Nat.le_refl _,y⟩
      rintro ⟨s,a,b,y⟩
      by_cases h : s=t+1
      · subst s;exact .inr y
      exact .inl ⟨s,a,by omega,y⟩
    rw [now,if_neg e]
    exact iff_of_false (by simp [boot]) (by rintro ⟨s,a,b,_⟩;omega)

theorem sticky (start s t : Nat) (g : s≤t) (h : (now F D start s).2=true) :
    (now F D start t).2=true := by
  obtain ⟨k,a,b,y⟩ := (hit ..).mp h
  exact (hit ..).mpr ⟨k,a,by omega,y⟩

theorem more (start s k : Nat) (g : start≤s) :
    now F D start (s+k)=segment F D s k (now F D start s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,now,if_pos (by omega),ih,segment]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
