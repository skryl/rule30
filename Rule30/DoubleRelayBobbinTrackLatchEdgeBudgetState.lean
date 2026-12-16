import Rule30.DoubleRelayBobbinTrackLatchDuoArrival

/-! An all-tick listener for an unknown transport delay. The timer
stores the elapsed residue since the preceding pulse, with seven
reserved for "no preceding pulse". The count saturates at k+1. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
set_option Elab.async false

structure State (k : Nat) where
  age : Fin 8
  count : Fin (k+2)
  deriving DecidableEq

variable {k : Nat} {g : Nat → Bool} {lit : Bool} {n a b : Nat}

def index (s : State k) : Fin (8*(k+2)) :=
  ⟨8*s.count.val+s.age.val,by omega⟩

theorem unique {s t : State k} (h : index s=index t) : s=t := by
  have e := congrArg Fin.val h
  cases s;cases t
  simp only [index] at e
  congr 1 <;> apply Fin.ext <;> omega

def valid (lit : Bool) (s : State k) (bit : Bool) := bit && decide (s.age.val=Duo.delta lit)

def next (lit : Bool) (s : State k) (bit : Bool) : State k :=
  ⟨if bit then 1 else if s.age.val=7 then 7 else
      ⟨(s.age.val+1)%7,by omega⟩,
    if valid lit s bit then ⟨min (k+1) (s.count.val+1),by omega⟩ else s.count⟩

def state (lit : Bool) (k : Nat) (g : Nat → Bool) : Nat → State k
  | 0 => ⟨7,⟨0,by omega⟩⟩
  | i+1 => next lit (state lit k g i) (g i)

def score (lit : Bool) (k : Nat) (g : Nat → Bool) (n : Nat) :=
  (state lit k g n).count.val

def alarm (lit : Bool) (k : Nat) (g : Nat → Bool) (n : Nat) :=
  decide (score lit k g n=k+1)

def heard (g : Nat → Bool) (t : Nat) := g t=true

def Match (lit : Bool) (f : Nat → Prop) (a b : Nat) :=
  TrackChime.adjacent f a b ∧ b%7=(a+Duo.delta lit)%7

theorem limit (lit : Bool) (k : Nat) (g : Nat → Bool) (n : Nat) : score lit k g n≤k+1 :=
  Nat.le_of_lt_succ (state lit k g n).count.isLt

theorem last (lit : Bool) (k : Nat) (g : Nat → Bool) (n : Nat) :
    let age := (state lit k g n).age.val
    (age=7 ∧ ∀j,j<n → ¬heard g j) ∨
    ∃a,heard g a ∧ a<n ∧ (∀j,a<j → j<n → ¬heard g j) ∧ age=(n-a)%7 := by
  induction n with
  | zero => exact .inl ⟨rfl,fun _ h => by omega⟩
  | succ n ih =>
    dsimp only at ih ⊢
    rw [state,next]
    cases e : g n
    · simp only [Bool.false_eq_true,if_false]
      have skip : ¬heard g n := by simp [heard,e]
      rcases ih with ⟨u,z⟩|⟨a,l,r,w,q⟩
      · rw [if_pos u]
        exact .inl ⟨rfl,fun j p => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with v|rfl
          · exact z j v
          exact skip⟩
      rw [if_neg (show (state lit k g n).age.val≠7 by omega)]
      refine .inr ⟨a,l,by omega,?_,?_⟩
      · intro j x y
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ y) with v|rfl
        · exact w j x v
        exact skip
      change ((state lit k g n).age.val+1)%7=_
      omega
    simp only [if_true]
    exact .inr ⟨n,e,by omega,fun j x y => by omega,by rw [Nat.add_sub_cancel_left];rfl⟩

theorem exact (lit : Bool) (k : Nat) (g : Nat → Bool) (n : Nat) :
    valid lit (state lit k g n) (g n)=true ↔ ∃a, Match lit (heard g) a n := by
  have l : Duo.delta lit<7 := by cases lit <;> decide
  rw [valid,Bool.and_eq_true,decide_eq_true_eq]
  rcases last lit k g n with ⟨u,y⟩|⟨a,x,r,f,h⟩
  · constructor
    · rintro ⟨_,v⟩;omega
    rintro ⟨a,⟨z,t,_⟩,_⟩
    exact (y a t z).elim
  constructor
  · rintro ⟨e,v⟩
    exact ⟨a,⟨x,r,e,f⟩,by omega⟩
  rintro ⟨b,⟨v,y,z,w⟩,t⟩
  have : a=b := by
    rcases Nat.lt_trichotomy a b with p|p|p
    · exact (f b p y v).elim
    · exact p
    exact (w a p r x).elim
  exact ⟨z,by omega⟩

theorem advance (lit : Bool) (k : Nat) (g : Nat → Bool) (n : Nat) :
    score lit k g (n+1)=
      if valid lit (state lit k g n) (g n) then min (k+1) (score lit k g n+1)
      else score lit k g n := by
  unfold score
  rw [state,next]
  cases valid lit (state lit k g n) (g n) <;> rfl

theorem mono (lit : Bool) (k : Nat) (g : Nat → Bool) (l : a≤b) :
    score lit k g a≤score lit k g b := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    have := limit lit k g b
    rw [advance]
    split <;> omega

theorem quiet (lit : Bool) (k : Nat) (g : Nat → Bool) (l : a≤b)
    (u : ∀i,a≤i → i<b → ¬heard g i) : score lit k g b=score lit k g a := by
  induction l with
  | refl => rfl
  | @step b h ih =>
    have e : g b=false := Bool.eq_false_iff.mpr (u _ h (Nat.lt_succ_self b))
    rw [advance,e,valid]
    exact ih (fun i j m => u _ j (by omega))

theorem stable (r : alarm lit k g a=true) (l : a≤b) : alarm lit k g b=true := by
  rw [alarm,decide_eq_true_eq] at r ⊢
  have := mono lit k g l
  have := limit lit k g b
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
