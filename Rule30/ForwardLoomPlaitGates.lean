import Rule30.ForwardLoomPlaitSource

/-! Physical clock for reading raw 3s and writing the current
phase on each raw 0. Each action takes six stationary visits.
Every action before the final probe stays quiet on the alarm rail. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine

inductive Key where
  | rise | blank | write | judge | reset | pad | release | probe
  deriving DecidableEq, Repr

def keys : Key → List Nat
  | .rise => [1,3,20,1,11,0]
  | .blank => [0,0,25,0,0,25]
  | .write => [0,0,0,0,4,4]
  | .judge => [4,1,11,2,13,0]
  | .reset => [0,1,6,0,3,2]
  | .pad => [1,6,1,6,6,26]
  | .release => [0,0,0,0,3,0]
  | .probe => [5,0,0,2,0,1]

def images : Key → List Phase
  | .rise => [7,0,1,4,2,1,6,8,5]
  | .blank => [0,1,2,3,4,5,6,7,8]
  | .write => [0,5,2,3,7,1,6,4,8]
  | .judge => [6,6,2,3,7,5,6,0,1]
  | .reset => [3,5,4,3,2,1,6,7,8]
  | .pad => [3,6,0,3,0,4,6,5,1]
  | .release => [7,2,8,4,1,6,0,3,5]
  | .probe => [0,5,7,2,4,1,6,8,3]

abbrev Stream := Nat → Key
def step (k : Key) (i : Phase) := (images k)[i.val]!
def eval (p : Stream) (i : Phase) : Nat → Phase
  | 0 => i
  | k+1 => step (p k) (eval p i k)

def six (k : Key) : Feed := fun n => Spindle.Circuit.op (keys k)[n]!
def control (p : Stream) : Feed := fun n => six (p (n/6)) (n%6)
def period6 := 73722
def Ready (x : Row) (p : Stream) (i : Phase) := Aligned x (control p) 0 i

variable {p q : Stream} {x : Row} {i : Phase} {n k : Nat}

set_option maxHeartbeats 7000000

theorem implemented (k : Key) (i : Phase) : state (six k) 0 i 6=step k i := by
  cases k <;> decide +revert +kernel

theorem quiet (k : Key) (n : Fin 6) (h : k≠.probe ∨ n.val≠0) : cost (six k n.val).pre<5 := by
  cases k <;> decide +revert +kernel

theorem block (p : Stream) (k : Nat) (i : Phase) :
    state (control p) (6*k) i 6=step (p k) i := by
  have e (n : Nat) (l : n≤6) :
      state (control p) (6*k) i n=state (six (p k)) 0 i n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),control,
        show (6*k+n)/6=k by omega,show (6*k+n)%6=n by omega,Nat.zero_add]
  exact (e 6 (by decide)).trans (implemented _ _)

theorem computed (p : Stream) (i : Phase) (k : Nat) :
    state (control p) 0 i (6*k)=eval p i k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block,eval]

theorem split (p q : Stream) (i : Phase) (k n : Nat) (h : ∀j,j<n → p (k+j)=q j) :
    eval p i (k+n)=eval q (eval p i k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,eval,eval,h _ (by omega),ih (fun j u => h j (by omega))]

theorem Ready.after (g : Ready x p i) (k : Nat) :
    Aligned (run x (period6*k)) (control p) (6*k) (eval p i k) := by
  have a := Aligned.after g (6*k)
  rwa [orbit,computed,Nat.zero_add,show period*(6*k)=period6*k by
    unfold period period6;omega] at a

theorem probeAt (p : Stream) (i : Phase) (n : Nat) :
    active (control p n) (state (control p) 0 i n) ↔
      ∃k,n=6*k ∧ p k=.probe ∧ eval p i k=4 := by
  have e (k : Nat) : control p (6*k)=six (p k) 0 := by
    rw [control,show 6*k/6=k by omega,show 6*k%6=0 by omega]
  constructor
  · intro h
    have u : p (n/6)=.probe ∧ n%6=0 := by
      apply Decidable.byContradiction
      intro q
      rw [control] at h
      exact (Nat.ne_of_lt (quiet _ ⟨n%6,by omega⟩ (by by_cases a : p (n/6)=.probe; exact .inr (fun b => q ⟨a,b⟩); exact .inl a))) h.1
    have v : n=6*(n/6) := by omega
    refine ⟨_,v,u.1,?_⟩
    rw [v,e,u.1,computed] at h
    exact (mark _).mp h
  rintro ⟨k,rfl,u,h⟩
  rw [e,u,computed,h]
  exact (mark _).mpr rfl

end Rule30.ForwardLoom.Plait
