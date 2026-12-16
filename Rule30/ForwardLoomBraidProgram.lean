import Rule30.ForwardLoomBraidRewrite

/-! Insert identity turns between successive instructions so the common
snapshots contain exactly the requested logical gate sequence. The data
and operation streams are independent of the initial register. -/
namespace Rule30.ForwardLoom.Braid.Shelf

def find {α : Type} (f : Nat → α) (z : α) (t : Nat) : Nat → α
  | 0 => if t=pick 0 then f 0 else z
  | n+1 => if t=pick (n+1) then f (n+1) else find f z t n

def spread {α : Type} (f : Nat → α) (z : α) (t : Nat) := find f z t t

variable {α : Type} (f : Nat → α) (z : α) {i k : Nat}

theorem found (h : i≤k) : find f z (pick i) k=f i := by
  induction k with
  | zero => rw [show i=0 by omega,find,if_pos rfl]
  | succ k ih =>
    rw [find]
    by_cases e : i=k+1
    · rw [e,if_pos rfl]
    have := gap (show i<k+1 by omega)
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem selected (i : Nat) : spread f z (pick i)=f i := by
  apply found
  induction i with
  | zero => omega
  | succ i ih =>
    have := gap (show i<i+1 by omega)
    omega

theorem idle (u : pick i<k) (v : k<pick (i+1)) : spread f z k=z := by
  have off (j : Nat) : k≠pick j := by
    rcases Nat.lt_or_ge i j with h|h
    · have := ordered (show i+1≤j by omega);omega
    have := ordered h;omega
  have e (j : Nat) : find f z k j=z := by
    induction j with
    | zero => rw [find,if_neg (off _)]
    | succ j ih => rw [find,if_neg (off _),ih]
  exact e _

def Tape.padded (p : Tape) : Tape := ⟨spread p.keys 12,spread p.data false⟩

theorem Tape.wait (p : Tape) (a : Bool) (u : pick i<k) (v : k≤pick (i+1)) :
    p.padded.acc a k=p.padded.acc a (pick i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=pick i
    · rw [e]
    have t : p.padded.keys k=12 := idle _ _ (show pick i<k by omega) (by omega)
    rw [Tape.acc,t,ih (by omega) (by omega)]
    exact (by decide : ∀d b : Bool,evaluate 12 d b=d) _ _

theorem Tape.serial (p : Tape) (a : Bool) (i : Nat) :
    p.padded.acc a (pick i)=p.acc a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := gap (show i<i+1 by omega)
    have z : p.padded.keys (pick i)=p.keys i := selected _ _ _
    have v : p.padded.data (pick i)=p.data i := selected _ _ _
    rw [p.wait a (i:=i) (by omega) (by omega),Tape.acc,z,v,ih]
    rfl

theorem Tape.entry (p : Tape) (a : Bool) (i : Nat) :
    p.padded.history a i=⟨p.keys i,p.acc a i,p.data i,false⟩ := by
  have z : p.padded.keys (pick i)=p.keys i := selected _ _ _
  have v : p.padded.data (pick i)=p.data i := selected _ _ _
  have r : p.padded.data (pick i+1)=false :=
    idle _ _ (show pick i<pick i+1 by omega) (by have := gap (show i<i+1 by omega);omega)
  rw [Tape.history,Tape.log,p.serial,z,v,r]

theorem Tape.parallel (p : Tape) (a : Bool) {i n : Nat} (e : i≤n) :
    let t := clock n
    let j := ↑t+address i
    let x := p.padded.row a
    run x t (j+8)=p.acc a i ∧ run x t j=p.data i ∧
      run x (t+12) (j-2)=p.acc a (i+1) := by
  have g := simultaneous p.padded a e
  have d : p.padded.data (pick i)=p.data i := selected _ _ _
  have r : p.padded.acc a (pick i+1)=p.acc a (i+1) := by
    have := gap (show i<i+1 by omega)
    rw [←p.serial a (i+1)]
    exact (p.wait a (i:=i) (by omega) (by omega)).symm
  dsimp only at g ⊢
  rw [p.serial,d,r] at g
  exact ⟨g.1,g.2.1,g.2.2.1⟩

end Rule30.ForwardLoom.Braid.Shelf
