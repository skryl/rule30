import Rule30.BobbinLogicReturnComplexityFormula

/-! Eliminate one quantifier by visiting the other address with a
two-letter phase switch. The two logical branches refer to one copy
of the matrix when the source word is represented by a DAG. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
open Action (act inv)
open Drift (Sends)
set_option Elab.async false

def floorBits (k : Nat) := List.replicate k false

def field (k m i : Nat) (w : Tape) (f : List Bool → Bool) :=
  ∀ xs : List Bool, xs.length=m →
    Signal (path (floorBits k ++ xs) i) w (bit (f xs))

def switch (k : Nat) := layers mirror k [3,1]

def other (n k i : Nat) (w : Tape) :=
  switch k ++ w ++ inv (6*n+i+1) (switch k)

def bind (k m i : Nat) (all : Bool) (w : Tape) :=
  combine (k+m+1) i all w (other (k+m+1) k i w)

def quantify (all : Bool) (f : List Bool → Bool) (xs : List Bool) :=
  connective all (f (false::xs)) (f (true::xs))

theorem change_bit (k i : Nat) (xs : List Bool) :
    Sends (path (floorBits k++false::xs) i) (switch k)
      (path (floorBits k++true::xs) i) [] := by
  have p : Sends (Memory.pulse false) [3,1] (Memory.pulse true) [] := ⟨rfl,rfl⟩
  have z := mirror_layers (floorBits k) [3,1]
  rw [show (floorBits k).length=k by simp [floorBits]] at z
  rw [path,path,address_add,address_add,address_cons,address_cons,List.append_assoc,
      List.append_assoc,List.append_assoc,List.append_assoc]
  exact z.thenRun (p.thenRun (Sends.empty _))

theorem other_ok {k i n : Nat} {xs : List Bool} {w : Tape} {d : Digit}
    (l : k+xs.length+1=n) (a : Signal (path (floorBits k++true::xs) i) w d) :
    Signal (path (floorBits k++false::xs) i) (other n k i w) d := by
  intro p
  have f (r : Digit) := ((change_bit k i xs).thenRun (Sends.empty [r])).1
  rw [other,Action.append,Action.append,f p,a]
  apply undo (f (p+d))
  rw [List.length_append,path_length,List.length_append,List.length_cons,
      show (floorBits k).length=k by simp [floorBits]]
  simp only [List.length_cons,List.length_nil]
  omega

theorem bind_ok {k m i : Nat} {w : Tape} {f : List Bool → Bool}
    (a : field k (m+1) i w f) (all : Bool) :
    field (k+1) m (i+1) (bind k m i all w) (quantify all f) := by
  intro xs l
  have e : floorBits (k+1)++xs=floorBits k++false::xs := by
    rw [show floorBits (k+1)=floorBits k++[false] from
      (List.replicate_append_replicate (a:=false) (n:=k) (m:=1)).symm,List.append_assoc]
    rfl
  rw [e]
  apply combine_ok
  · simp [floorBits,l,Nat.add_assoc]
  · exact a _ (by simp [l])
  exact other_ok (by rw [l]) (a _ (by simp [l]))

/-- Both lists put the innermost variable first. True means universal. -/
def eval : List Bool → (List Bool → Bool) → Bool
  | [], f => f []
  | q::qs, f => eval qs (quantify q f)

def close (k i : Nat) (w : Tape) (qs : List Bool) : Tape :=
  match qs with
  | [] => w
  | q::us => close (k+1) (i+1) (bind k us.length i q w) us

theorem close_ok {k i : Nat} {w : Tape} {f : List Bool → Bool} (qs : List Bool)
    (a : field k qs.length i w f) :
    Signal (path (floorBits (k+qs.length)) (i+qs.length)) (close k i w qs)
      (bit (eval qs f)) := by
  induction qs generalizing k i w f with
  | nil =>
    simpa [close,eval] using a [] rfl
  | cons q qs ih =>
    rw [close,eval,List.length_cons,
      show k+(qs.length+1)=k+1+qs.length by omega,
      show i+(qs.length+1)=i+1+qs.length by omega]
    exact ih (bind_ok a q)

def prepare (qs : List Bool) (e : Matrix) (d : Nat) :=
  close 0 d (e.code qs.length d) qs

theorem prepare_ok (qs : List Bool) (e : Matrix) (d : Nat) (l : e.height≤d) :
    Signal (path (floorBits qs.length) (d+qs.length)) (prepare qs e d) (bit (eval qs e.eval)) := by
  have a : field 0 qs.length d (e.code qs.length d) e.eval := by
    intro ys h
    rw [←h]
    exact e.correct ys d l
  simpa [prepare] using close_ok qs a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
