import Rule30.Penta

/-! It is convenient to rotate at a cut inside a generation.
Walking one high at a time permits these additional cuts without
changing whether the FIFO eventually drains. -/
namespace Rule30.Penta

def pop (P : Tape) (s : State) : State :=
  match s.ones with
  | [] => s
  | r::w => ⟨next s.write r,w++put P s.write r⟩

def walk (P : Tape) (s : State) : Nat → State
  | 0 => s
  | n+1 => pop P (walk P s n)

theorem walk.add (P : Tape) (s : State) (k n : Nat) :
    walk P s (k+n)=walk P (walk P s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,walk,ih];rfl

theorem empty (P : Tape) (s : State) (e : s.ones=[]) (n : Nat) :
    walk P s n=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,pop,e]

theorem prefixRun (P : Tape) (p : Digit) (u v : Tape) :
    walk P ⟨p,u++v⟩ u.length=pre v (send P p u) := by
  induction u generalizing p v with
  | nil => simp [walk,send,pre]
  | cons r u ih =>
    rw [List.length_cons,Nat.add_comm,walk.add]
    change walk P ⟨next p r,(u++v)++put P p r⟩ u.length=_
    rw [List.append_assoc,ih,send]
    simp only [pre,List.append_assoc]

theorem fullRun (P : Tape) (s : State) :
    walk P s s.ones.length=turn P s := by
  have h := prefixRun P s.write s.ones []
  rw [List.append_nil] at h
  exact h

def date (P : Tape) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => date P s n+(turns P s n).ones.length

theorem atDate (P : Tape) (s : State) (n : Nat) :
    walk P s (date P s n)=turns P s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [date,walk.add,ih,fullRun,turns]

theorem dateBound (P : Tape) (s : State) (n : Nat) : s.ones.length≤date P s (n+1) := by
  induction n with
  | zero => rw [date,date,Nat.zero_add];exact Nat.le_refl _
  | succ n ih => rw [date];omega

theorem equivalent (P : Tape) (s : State) :
    drains P s ↔ ∃t,(walk P s t).ones=[] := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨date P s n,by rwa [atDate]⟩
  rintro ⟨t,h⟩
  by_cases e : ∃n,(turns P s n).ones=[]
  · exact e
  have b (n : Nat) : n≤date P s n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have d := List.length_pos_iff.mpr (show (turns P s n).ones≠[] from
        fun f=>e ⟨n,f⟩)
      rw [date];omega
  refine ⟨t,?_⟩
  have g := empty P (walk P s t) h (date P s t-t)
  rw [←walk.add,Nat.add_sub_of_le (b t),atDate] at g
  rw [g,h]

end Rule30.Penta
