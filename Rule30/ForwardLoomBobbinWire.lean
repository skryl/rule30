import Rule30.ForwardLoomBobbinHead

/-! A periodic west control for the stationary Holly return.
Every group uses the same first probe. Only the two cursor
positions d and 5d+8 change the rest of the instructions. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine

def code : Mode → Phase
  | .x => 6
  | .y => 3
  | .w => 5
  | .z => 0
  | .f => 2
  | .g => 8
  | .h => 7
  | .d => 1
  | .e => 4

theorem unique (i j : Mode) : code i=code j ↔ i=j := by cases i <;> cases j <;> decide

def extra : Nat → Op
  | 16 => ⟨false,[0,2],[0],by decide⟩
  | 23 => ⟨true,[0,0,0],[0],by decide⟩
  | k => opcode k

def order : Task → List Nat
  | .wait => [5,1,2,23,0,0,1]
  | .wrap => [5,4,3,6,6,0,4]
  | .drain => [5,2,3,0,3,23,16]

def wire (c : Task) : Feed := fun n => extra (order c)[n]!
def feed (d : Nat) : Feed := fun n => wire (op d (n/7)) (n%7)
def stride : Nat := 86009
def Ready (x : Row) (d : Nat) (i : Mode) := Aligned x (feed d) 0 (code i)
def board (d : Nat) (i : Mode) := place (supply (feed d) 0) (code i)

theorem starts (d : Nat) (i : Mode) : Ready (board d i) d i := initial _ _ _

theorem repeats (d : Nat) : Repeats (feed d) 0 (7*span d) := by
  refine ⟨by unfold span;omega,fun n _ => ?_⟩
  rw [feed,feed,show (n+7*span d)/7=n/7+span d by omega,
    show (n+7*span d)%7=n%7 by omega,op,op,Nat.add_mod_right]

theorem common (d : Nat) :
    ∃e : Encoding,∀i : Mode,Ready (e.row (List.replicate (code i).val false)) d i := by
  obtain ⟨a,b,q,_,g⟩ := recurring (repeats d)
  refine ⟨install (feed d) a b q,fun i => ?_⟩
  have z := g (List.replicate (code i).val false)
  rwa [reads] at z

theorem probe (d k : Nat) : feed d (7*k)=opcode 5 := by
  rw [feed,show 7*k%7=0 by omega]
  cases op d (7*k/7) <;> rfl

theorem silent (d n : Nat) (l : n%7≠0) : cost (feed d n).pre<5 := by
  have e (c : Task) : ∀r : Fin 7,r.val≠0 → cost (wire c r.val).pre<5 := by
    cases c <;> decide +kernel
  exact e _ ⟨n%7,by omega⟩ l

set_option maxHeartbeats 2500000

theorem step (c : Task) (i : Mode) :
    state (wire c) 0 (code i) 7=code (action c i) := by
  cases c <;> cases i <;> decide +kernel

theorem block (d k : Nat) (i : Mode) :
    state (feed d) (7*k) (code i) 7=code (action (op d k) i) := by
  have e (n : Nat) (l : n≤7) :
      state (feed d) (7*k) (code i) n=state (wire (op d k)) 0 (code i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),feed,
        show (7*k+n)/7=k by omega,show (7*k+n)%7=n by omega,Nat.zero_add]
  exact (e 7 (by decide)).trans (step _ _)

theorem computed (d : Nat) (i : Mode) (k : Nat) :
    state (feed d) 0 (code i) (7*k)=code (track d i k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block,track]

theorem activeAt (d : Nat) (i : Mode) (n : Nat) :
    active (feed d n) (state (feed d) 0 (code i) n) ↔ ∃k,n=7*k ∧ track d i k=.e := by
  constructor
  · intro a
    have l : n%7=0 := by
      apply Decidable.byContradiction
      intro u
      have := silent d n u
      have := a.1
      omega
    have e : n=7*(n/7) := by omega
    refine ⟨_,e,?_⟩
    rw [e,computed,probe,mark] at a
    exact (unique _ .e).mp a
  rintro ⟨k,rfl,a⟩
  rw [computed,probe,mark,a]
  rfl

end Rule30.ForwardLoom.Bobbin
