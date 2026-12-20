import Rule30.BobbinRelayRailFifteenBranchDispatch

/-!
A return from the five-state controller to the period-15 counter.
The basic path accepts four of the five labels. The full path inserts
one more ordinary OR instruction and accepts all five labels.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Dispatch
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def turn := 0x639b86c1dbe1c30
def path : Plan := [
  (2,[cold,hot,warm,hot]),
  (6,[hot,cold,hot,warm,hot]),
  (6,[hot,cold,cold,hot,warm,hot]),
  (5,[cold,cold,hot,cold,hot,warm,hot]),
  (5,[hot,warm,hot,warm,cold,hot,warm,hot]),
  (4,[cold,hot,cold,hot,cold,cold,hot,warm,hot]),
  (4,[hot,warm,hot,cold,hot,cold,cold,hot,warm,hot]),
  (5,[cold,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot]),
  (4,[hot,cold,hot,cold,hot,cold,hot,cold,cold,hot,warm,hot]),
  (5,[hot,warm,cold,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot]),
  (8,[cold,hot,cold,hot,cold,cold,hot,warm,hot,hot,warm,hot,warm,hot]),
  (4,[hot,warm,cold,hot,cold,hot,hot,hot,warm,hot,cold,cold,hot,warm]),
  (2,[hot,warm,hot,cold,cold,hot,cold,hot,hot,warm,hot,warm,hot,warm])]

theorem set : verify target path turn [cold,hot,cold]=true := by decide +kernel

theorem clear : walk [hot] turn.testBit 60=[cold] := by decide +kernel

def output (s : Tape) := Rec.concat turn.testBit 60 (endStock s)
def exitStock (s : Tape) := Contact.instruction (output s)
def active (a : State) := a != 4

variable {x s : Tape} {n i : Nat} {a : State} {b v : Bool}

theorem convert (h : Contact.Ready x n a (output s)) (l : a≠0) :
    Loaded (passes x 4) (n+162) (a == 1).toNat s := by
  have w : Window x n 60 turn.testBit := fun j hj => (congrFun h.tail j).trans (if_pos hj)
  apply finish (n:=n+60) _ (by rw [Rec.split,h.tail,output,Rec.tail])
  by_cases e : a=1
  · subst a
    have u : At x n [cold,hot,cold] := by
      change trace x n 3=_
      rw [triple,h.active];rfl
    exact proven (s:=path) (w:=turn) u w set
  rw [show (a == 1)=false by simp [e]]
  have f (a : State) : a≠0 → a≠1 → (key a).1=hot := by decide +revert +kernel
  have u : At x n [hot] := by
    change [(inlet x n).1]=_
    rw [h.active,f a l e]
  exact (w.sweep u).trans clear

theorem send (h : Contact.Ready x n a (exitStock s)) :
    Loaded (passes x 7) (n+198) (active a).toNat s := by
  have e (a : State) : Contact.target a (Contact.value a)≠0 ∧
      (Contact.target a (Contact.value a) == 1)=active a := by decide +revert +kernel
  rw [←(e a).2]
  exact convert (Contact.next h) (e a).1

theorem step (h : Contact.Ready x n a (packed b s)) :
    Contact.Ready (passes x 3) (n+36) (act b a) s := by
  have eq (j : Nat) (l : j<36) : drop x n j=mask b j :=
    (congrFun h.tail j).trans (if_pos l)
  have w : Holds (passes x 3) n (act b a) := by
    refine ⟨b,fun j l => ?_⟩
    have e := congrFun (Rail.read x n) j
    rw [h.active,Rail.compare eq _ l, Rail.output _ _ _ l] at e
    exact e
  refine ⟨w.carries,?_⟩
  apply unload (q:=boundary)
  · rw [stream,Rail.agree eq,h.active,Rail.terminal]
  rw [Rec.split,h.tail,packed,Rec.tail]

def gate (b : Bool) (s : Tape) := input (packed b (output s))

theorem combine (h : Contact.Ready x n (label v) (packed b (output s))) :
    Loaded (passes x 7) (n+198) (v && !b).toNat s := by
  have e (b v : Bool) : act b (label v)≠0 ∧
      (act b (label v) == 1)=(v && !b) := by decide +revert +kernel
  rw [←(e b v).2]
  exact convert (step h) (e b v).1

theorem execute (h : Loaded x n i (gate b s)) :
    Loaded (passes x 10) (n+214) (nor i b).toNat s := by
  rw [show nor i b=((i == 0) && !b) by cases i <;> cases b <;> simp [nor]]
  exact combine (ordinary h)

theorem controls (h : Loaded x n i (gate b s)) :
    passes x 3 (n+13)=(i == 0) ∧ passes x 3 (n+18)=b :=
  ⟨contact h,(congrFun (ordinary h).tail 2).trans (Rail.literal b)⟩

theorem override (h : Loaded x n i (gate b s)) (v : Bool) :
    Loaded (passes (replace (passes x 3) (n+13) v) 7) (n+214) (v && !b).toNat s :=
  combine (forced h v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Dispatch
