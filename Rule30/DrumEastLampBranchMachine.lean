import Rule30.DrumEastLampBranchShift

/-! A four-state transducer with arbitrary binary-input transitions
and a state readout at a fixed period. Its incoming sequence uses a
bounded repetition code. The old state comes from the preceding group. -/
namespace Rule30.DrumEast.Lamp.Branch
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

abbrev Transition := Bool → Stream.Logic.Map
abbrev Tables := Nat → Transition

/-- Prepare the inverse of the final gate (A,B) ↦ (B,A XOR B). -/
def stage (f : Transition) (d : Bool) : Stream.Logic.Map := fun a b =>
  let z := f d a b
  (xor z.1 z.2,z.1)

def op (f : Transition) (d : Bool) (k : Nat) :=
  Stream.Logic.op (Stream.Logic.pairTable (stage f d)) k

def dispatch (f : Transition) (k : Nat) := word (op f false k) (op f true k)
def command (f : Transition) (i : Nat) := if i=21 then 6 else dispatch f (i/7) (i%7)

def program (fs : Tables) (s : Nat → Bool) : Program :=
  fun i => (command (fs (i/22)) (i%22),s (i/22))

def runState (fs : Tables) (s : Nat → Bool) (a b : Bool) : Nat → Pair
  | 0 => (a,b)
  | j+1 =>
    let q := runState fs s a b j
    fs j (s j) q.1 q.2

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem boundary (i : Nat) :
    (program fs s i).1=6 ↔ i%22=21 := by
  dsimp only [program,command]
  split
  · simp_all
  rename_i h
  exact iff_of_false (noBoundary _ _ (Nat.mod_lt _ (by decide))) h

theorem copies (f : Transition) (k : Nat) :
    reads (op f false k) (op f true k) 7≤2 := (certified ..).2.1

theorem atSlot (k : Nat) (l : k<3) (i : Nat) (g : i<7) :
    program fs s (22*j+7*k+i)=(dispatch (fs j) k i,s j) := by
  rw [program,show (22*j+7*k+i)/22=j by omega,show (22*j+7*k+i)%22=7*k+i by omega,
    command,if_neg (by omega),show (7*k+i)/7=k by omega,show (7*k+i)%7=i by omega]

theorem source (k : Nat) (l : k<3) (i : Nat) (g : i<7)
    (read : 16≤dispatch (fs j) k i) :
    let r := 22*j+7*k+i
    row (program fs s) a b tail (-10546-12540*(r:Int))=s j := by
  dsimp only
  rw [literal _ _ _ _ _ (by rw [atSlot fs s j k l i g];exact read),atSlot fs s j k l i g]

theorem shifted (k : Nat) (l : k<3) :
    let p := program fs s
    let q := state p a b (22*j+7*k)
    state p a b (22*j+7*k+7)=(q.2,Gate.result (op (fs j) (s j) k) q.1 q.2) := by
  have h := shift (lo:=op (fs j) false k) (hi:=op (fs j) true k) (d:=s j)
    (atSlot fs s j k l) a b
  rw [show (if s j then op (fs j) true k else op (fs j) false k)=
    op (fs j) (s j) k by cases s j <;> rfl] at h
  exact h

theorem transformed :
    let p := program fs s
    let q := state p a b (22*j)
    state p a b (22*j+21)=stage (fs j) (s j) q.1 q.2 := by
  have e := shifted fs s a b j 0 (by decide)
  have f := shifted fs s a b j 1 (by decide)
  have g := shifted fs s a b j 2 (by decide)
  dsimp only at e f g ⊢
  rw [g,f,e]
  exact Stream.Logic.allPairs _ _ _

theorem markerGate :
    step 6 (s j) (stage (fs j) (s j) a b)=fs j (s j) a b := by
  exact (show ∀d : Bool,∀q : Pair,step 6 d (xor q.1 q.2,q.1)=q by
    intro d q
    rcases q with ⟨u,v⟩
    cases d <;> cases u <;> cases v <;> rfl) _ _

/-- At every group boundary the live packet carries the full specified
four-state trajectory. Both input-indexed maps may be arbitrary. -/
theorem trajectory :
    state (program fs s) a b (22*j)=runState fs s a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : program fs s (22*j+21)=(6,s j) := by
      rw [program,show (22*j+21)/22=j by omega,show (22*j+21)%22=21 by omega,command,if_pos rfl]
    rw [show 22*(j+1)=22*j+21+1 by omega,state,e,transformed,ih,runState]
    exact markerGate fs s _ _ j

/-- The two ordinary single-site port samples are the new state, in
order. Both dates are independent of the maps, streams and outcomes. -/
theorem physical :
    let x := row (program fs s) a b tail
    let q := runState fs s a b (j+1)
    view x (182052+188760*j) 517=q.1 ∧ view x (190632+188760*j) 517=q.2 := by
  have e := trajectory fs s a b (j+1)
  rw [show 22*(j+1)=22*j+21+1 by omega] at e
  have u := port (program fs s) a b tail (22*j+20)
  have v := port (program fs s) a b tail (22*j+21)
  rw [show 10452+8580*(22*j+20)=182052+188760*j by omega] at u
  rw [show 10452+8580*(22*j+21)=190632+188760*j by omega] at v
  exact ⟨u.trans (congrArg Prod.fst e),v.trans (congrArg Prod.snd e)⟩

end Rule30.DrumEast.Lamp.Branch
