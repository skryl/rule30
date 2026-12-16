import Rule30.HiddenTileHollySixteenTenTagScript

/-! The live queue implements a one-bit counter. Incrementing at
one or decrementing at zero empties the queue. A valid command
restores the next bit at the same physical site. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream.Counter
open Count (found anchor)

abbrev Request := Fin 3
abbrev Program := Nat → Request
def encode (q : Request) : Op := ⟨q.val+2,by omega⟩
def stream (p : Program) : Feed := fun n => encode (p n)
def seed (b : Bool) : State := if b then 6 else 5
def stored (b : Bool) : State := if b then 9 else 1
def allowed (b : Bool) (q : Request) := (q=0 → b=true) ∧ (q=2 → b=false)
def update (b : Bool) (q : Request) := if q=1 then b else decide (q=2)
def state (p : Program) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => update (state p b n) (p n)
def safe (p : Program) (b : Bool) (n : Nat) := ∀k,k<n → allowed (state p b k) (p k)
def atStep (n : Nat) := 3*n+2
def value (p : Program) (b : Bool) (n : Nat) := position (stream p) (seed b) n
def append (o : Op) (i : State) := output o (slot i)
def advance (o : Op) (i : State) := Cut.arrive (Cut.arrive (append o i))
def deadline (p : Program) (b : Bool) (n : Nat) :=
  if state p b n then atStep (n+2) else atStep (n+1)

variable {p : Program} {b : Bool} {n k : Nat} {x : Row}

theorem push (p : Program) (b : Bool) (n : Nat) :
    value p b (atStep n+1)=append (stream p n) (value p b (atStep n)) := by
  rw [value,value,position,move,if_pos (by unfold atStep;omega),cmd,
    show atStep n/3=n by unfold atStep;omega]
  rfl

theorem pop (p : Program) (b : Bool) (n : Nat) :
    value p b (atStep n+2)=Cut.arrive (append (stream p n) (value p b (atStep n))) := by
  have h : value p b (atStep n+2)=Cut.arrive (value p b (atStep n+1)) := by
    rw [value,value,position,move,if_neg (by unfold atStep;omega)]
  rw [h,push]

theorem visit (p : Program) (b : Bool) (n : Nat) :
    value p b (atStep (n+1))=advance (stream p n) (value p b (atStep n)) := by
  have h : value p b (atStep n+3)=Cut.arrive (value p b (atStep n+2)) := by
    rw [value,value,position,move,if_neg (by unfold atStep;omega)]
  rw [show atStep (n+1)=atStep n+3 by unfold atStep;omega,h,pop]
  rfl

theorem validStep (b : Bool) (q : Request) (a : allowed b q) :
    advance (encode q) (stored b)=stored (update b q) := by
  unfold allowed at a
  decide +revert +kernel

theorem activeBit (g : safe p b n) : value p b (atStep n)=stored (state p b n) := by
  induction n with
  | zero =>
    have h : value p b (atStep 0)=stored b := by cases b <;> rfl
    exact h
  | succ n ih =>
    rw [visit,ih (fun k a => g _ (by omega)),state,stream,validStep _ _ (g n (by omega))]

theorem reads (g : Present x (supply (stream p) 0) (seed b)) (a : safe p b n) :
    run x (period*atStep n+14) 3=state p b n := by
  have h := read g (atStep n) 1 true
  change run x (period*atStep n+14) 3=expected (tape (value p b (atStep n))) 1 true at h
  rw [activeBit a] at h
  exact h.trans ((by decide : ∀v : Bool,expected (tape (stored v)) 1 true=v) _)

theorem staysEmpty (p : Program) (b : Bool) (u : value p b n=0) (h : n≤k) :
    value p b k=0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => exact u
  | succ m ih =>
    unfold value at ih ⊢
    rw [Nat.add_succ,position,ih,move]
    split
    · exact (by decide : ∀o : Op,output o (slot 0)=0) _
    rfl

theorem forever (g : ∀n,safe p b n) (k : Nat) : value p b k≠0 := by
  intro e
  have z := staysEmpty p b e (show k≤atStep k by unfold atStep;omega)
  rw [activeBit (g k)] at z
  exact (by decide : ∀v : Bool,stored v≠0) _ z

theorem over (a : safe p b n) (l : ¬allowed (state p b n) (p n)) :
    value p b (deadline p b n-1)=1 ∧ value p b (deadline p b n)=0 := by
  have h := activeBit a
  unfold allowed at l
  rw [deadline]
  split
  · rename_i e
    rw [e] at h l
    have t : p n=2 := by apply Decidable.byContradiction;intro u;exact l ⟨fun _ => rfl,fun v => False.elim (u v)⟩
    have z : value p b (atStep (n+1))=5 := by rw [visit,h,stream,t];rfl
    rw [show atStep (n+2)-1=atStep (n+1)+2 by unfold atStep;omega,pop,visit p b (n+1),z]
    exact (by decide +kernel : ∀o : Op,Cut.arrive (append o 5)=1 ∧ advance o 5=0) _
  rename_i e
  have d : state p b n=false := Bool.eq_false_iff.mpr e
  rw [d] at h l
  have t : p n=0 := by apply Decidable.byContradiction;intro u;exact l ⟨fun v => False.elim (u v),fun _ => rfl⟩
  rw [show atStep (n+1)-1=atStep n+2 by unfold atStep;omega,pop,visit,h,stream,t]
  exact ⟨rfl,rfl⟩

theorem stopped (a : safe p b n) (l : ¬allowed (state p b n) (p n)) (k : Nat) :
    queue (stream p) (seed b) k=[] ↔ deadline p b n≤k := by
  rw [←Stream.empty]
  obtain ⟨u,v⟩ := over a l
  refine ⟨fun e => ?_,staysEmpty p b v⟩
  apply Decidable.byContradiction
  intro h
  have z := staysEmpty p b (n:=k) e (show k≤deadline p b n-1 by omega)
  rw [u] at z
  contradiction

theorem silent (g : Present x (supply (stream p) 0) (seed b)) (a : ∀n,safe p b n) :
    ¬∃t,found x t := by
  rw [appears g]
  rintro ⟨k,h⟩
  exact forever a k ((Stream.empty _ _ _).mpr h)

theorem detector (g : Present x (supply (stream p) 0) (seed b))
    (a : safe p b n) (l : ¬allowed (state p b n) (p n)) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ deadline p b n≤k := by
  simp only [decode g,stopped a l]

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream.Counter
