import Rule30.ForwardLoomBobbinLoad

/-! Two seven-opcode implementations of the same FIFO transition.
Only the first opcode in the listening implementation can announce
an empty packet. A blocked receiver preserves the transition. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine

abbrev Gate := Nat → Bool

def quiet : Bobbin.Task → List Nat
  | .wait => [1,8,20,8,2,23,25]
  | .wrap => [16,23,8,3,23,4,8]
  | .drain => [16,16,16,16,16,16,16]

def cmd : Nat → Op
  | 20 => ⟨true,[0],[0,0,0],by decide⟩
  | 25 => ⟨true,[0,0,0,0],[],by decide⟩
  | k => extra k

def links (b : Bool) (c : Bobbin.Task) : Feed :=
  if b then wire c else fun n => cmd (quiet c)[n]!

def plan (d : Nat) (p : Gate) : Feed := fun n =>
  links (p (n/7)) (op d (n/7)) (n%7)

def Loaded (x : Row) (d : Nat) (p : Gate) (i : Mode) := Aligned x (plan d p) 0 (code i)
def sample (d : Nat) (p : Gate) (i : Mode) := place (supply (plan d p) 0) (code i)

theorem installed (d : Nat) (p : Gate) (i : Mode) : Loaded (sample d p i) d p i := initial _ _ _

theorem probe (d k : Nat) (p : Gate) :
    plan d p (7*k)=links (p k) (op d k) 0 := by
  rw [plan,show 7*k/7=k by omega,show 7*k%7=0 by omega]

theorem openGate (c : Bobbin.Task) : links true c 0=opcode 5 := by cases c <;> rfl

theorem closed (c : Bobbin.Task) (n : Fin 7) : cost (links false c n.val).pre<5 := by
  cases c <;> decide +revert +kernel

theorem quietAt (d n : Nat) (p : Gate) (l : n%7≠0) : cost (plan d p n).pre<5 := by
  unfold plan
  cases p (n/7)
  · exact closed _ ⟨n%7,by omega⟩
  exact Bobbin.silent d n l

set_option maxHeartbeats 2800000

theorem result (b : Bool) (c : Bobbin.Task) (i : Mode) :
    state (links b c) 0 (code i) 7=code (action c i) := by
  cases b
  · cases c <;> cases i <;> decide +kernel
  exact Bobbin.step _ _

theorem block (d k : Nat) (p : Gate) (i : Mode) :
    state (plan d p) (7*k) (code i) 7=code (action (op d k) i) := by
  have e (n : Nat) (l : n≤7) : state (plan d p) (7*k) (code i) n=
      state (links (p k) (op d k)) 0 (code i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),plan,
        show (7*k+n)/7=k by omega,show (7*k+n)%7=n by omega,Nat.zero_add]
  exact (e 7 (by decide)).trans (result _ _ _)

theorem computed (d : Nat) (p : Gate) (i : Mode) (k : Nat) :
    state (plan d p) 0 (code i) (7*k)=code (track d i k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block,track]

theorem enabled (d k : Nat) (p : Gate) (i : Mode) :
    active (plan d p (7*k)) (code i) ↔ p k=true ∧ i=.e := by
  rw [probe]
  cases p k
  · exact iff_of_false (fun a => (Nat.ne_of_lt (closed (op d k) 0)) a.1)
      (by simp)
  rw [openGate,mark,eq_self,true_and]
  exact Bobbin.unique _ .e

theorem activeAt (d : Nat) (p : Gate) (i : Mode) (n : Nat) :
    active (plan d p n) (state (plan d p) 0 (code i) n) ↔
      ∃k,n=7*k ∧ p k=true ∧ track d i k=.e := by
  constructor
  · intro a
    have l : n%7=0 := by
      apply Decidable.byContradiction
      intro u
      have := quietAt d n p u
      have := a.1
      omega
    have e : n=7*(n/7) := by omega
    refine ⟨_,e,?_⟩
    rwa [e,computed,enabled] at a
  rintro ⟨k,rfl,a⟩
  rwa [computed,enabled]

end Rule30.ForwardLoom.Retry
