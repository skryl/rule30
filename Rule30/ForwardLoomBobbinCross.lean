import Rule30.ForwardLoomBobbinCrossBudget

/-! Two ways to meet the one-match promise uniformly. Four terms
evaluate an arbitrary truth table. A one-hot address reads the
generated bit of a chosen entry in a row of any length. Both control
the entire destination FIFO. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open HiddenTile.Ivy.Fifo (Word line)
open Release (Gate change verdict)
set_option Elab.async false

/-- A disabled term copies a into both fields, so it can never match.
An enabled term copies each operand with a chosen polarity. -/
def clause (g : Gate) (a b : Bool) (v : Pair) : Pair :=
  if verdict g v.1 v.2 then (a != v.1,b == v.2) else (a,a)

def query (g : Gate) (a b : Bool) : Row :=
  [(false,false),(false,true),(true,false),(true,true)].map (clause g a b)

theorem four (g : Gate) (a b : Bool) :
    (query g a b).length=4 ∧ hits (query g a b)=(verdict g a b).toNat := by
  decide +revert +kernel

theorem renewed (n : Nat) (g : Gate) (a b : Bool) :
    row n (query g a b)=query g (change n a) (change n b) := by
  rw [row,query,List.map_map,query]
  apply congrArg (fun f => List.map f _)
  funext v
  rcases v with ⟨x,y⟩
  simp only [Function.comp_apply,clause,update,Release.parity]
  cases verdict g x y <;> cases a <;> cases b <;> cases x <;> cases y <;> split <;> rfl

theorem dispatch (n : Nat) (s t : State) (g : Gate) (a b : Bool) :
    turns (scan 0 (seed n s t (query g a b))) (n+8)=
      if verdict g (change n a) (change n b) then t else s := by
  have h := run n s t (query g a b) (by
    rw [renewed,(four ..).2]
    exact Bool.toNat_le _)
  rw [found,renewed,(four ..).2] at h
  simpa using h

def idle (n : Nat) (xs : Word) : Row := xs.map fun b => (change n true,b)
def address (n : Nat) (l : Word) (b : Bool) (r : Word) :=
  idle n l ++ (change n false,b)::idle n r

theorem skip (n : Nat) (xs : Word) (zs : Row) :
    hits (row n (idle n xs++zs))=hits (row n zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : hit (update n (change n true,x))=false := by
      rw [hit,update]
      dsimp only
      rw [Release.resume n n _ (Nat.le_refl _),Nat.sub_self]
      rfl
    rw [idle,List.map_cons,←idle,List.cons_append,row,List.map_cons,hits.cons,h]
    exact ih

theorem matchAt (n : Nat) (l : Word) (b : Bool) (r : Word) :
    hits (row n (address n l b r))=(change n b).toNat := by
  have p : hits (row n (idle n r))=0 := by
    have f := skip n r []
    rw [List.append_nil] at f
    exact f
  rw [address,skip,row,List.map_cons,hits.cons,←row,p,Nat.zero_add,hit,update]
  dsimp only
  rw [Release.resume n n _ (Nat.le_refl _),Nat.sub_self]
  rfl

theorem lookup (n : Nat) (s t : State) (l : Word) (b : Bool) (r : Word) :
    turns (scan 0 (seed n s t (address n l b r))) (n+8)=if change n b then t else s := by
  have h := run n s t (address n l b r) (by rw [matchAt];exact Bool.toNat_le _)
  rw [found,matchAt] at h
  simpa using h

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
