import Rule30.BobbinRelayRailFifteenBranchNor

/-!
A generated zero flag from a period-15 counter. The flag is a single
site in a new sixteen-ray register. It controls which of two states
reaches the standard five-state rail. Forcing this site alone suffices
to choose either state, leaving the full continuation unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Dispatch
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def plate : Tape := (0x8458 : Nat).testBit
def written (z : Bool) : Tape := (if z then 0x61aa else 0x5ae5 : Nat).testBit
def incoming (z : Bool) : Signal :=
  if z then (cold,hot,warm) else (hot,warm,hot)
def terminal : Signal := (warm,hot,warm)
def label (z : Bool) : State := if z then 3 else 2
def input (s : Tape) := Rec.concat plate 16 (load terminal s)

theorem table (z : Bool) :
    sweep (incoming z) plate 16=terminal ∧ written z 13=z ∧
    ∀ i : Fin 16,emit (incoming z) plate i.val=written z i.val := by
  decide +revert +kernel

private theorem digits (q : Carry) : ∃ i,trit i=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem transfer (q : Signal) (z v : Bool) :
    sweep q (replace (written z) 13 v) 16=key (label v) := by
  have e (i j k : Fin 3) (z v : Bool) :
      sweep (trit i,trit j,trit k) (replace (written z) 13 v) 16=key (label v) := by
    decide +revert +kernel
  rcases q with ⟨a,b,c⟩
  obtain ⟨i,rfl⟩ := digits a
  obtain ⟨j,rfl⟩ := digits b
  obtain ⟨k,rfl⟩ := digits c
  exact e i j k z v

variable {x s : Tape} {n i : Nat}

theorem enter (h : Has x n i) : inlet x n=incoming (i == 0) := by
  apply injective
  cases i with
  | zero => exact (At.take (a:=[cold,hot,warm]) (b:=[hot,hot]) h).1
  | succ i =>
    rw [show (i+1 == 0)=false by simp]
    exact (At.take (a:=[hot,warm,hot]) (b:=pulse15.drop 3) h.cons.1).1

theorem generateFrom {z : Bool} (a : inlet x n=incoming z) (e : drop x n=input s) :
    Window (passes x 3) n 16 (written z) ∧ drop (passes x 3) (n+16)=s := by
  have eq (j : Nat) (l : j<16) : drop x n j=plate j :=
    (congrFun e j).trans (if_pos l)
  constructor
  · intro j hj
    have r := congrFun (Rail.read x n) j
    rw [a,Rail.compare eq _ hj] at r
    exact r.trans ((table _).2.2 ⟨j,hj⟩)
  apply unload (q:=terminal)
  · rw [stream,Rail.agree eq,a,(table _).1]
  rw [Rec.split,e,input,Rec.tail]

theorem generate (h : Loaded x n i (input s)) :
    Window (passes x 3) n 16 (written (i == 0)) ∧ drop (passes x 3) (n+16)=s :=
  generateFrom (enter h.value) h.tail

theorem contact (h : Loaded x n i (input s)) :
    passes x 3 (n+13)=(i == 0) :=
  ((generate h).1 _ (by decide)).trans (table _).2.1

theorem fromSignal {z : Bool} (a : Window (passes x 3) n 16 (written z))
    (r : drop (passes x 3) (n+16)=s) (v : Bool) :
    Contact.Ready (replace (passes x 3) (n+13) v) (n+16) (label v) s := by
  have e (j : Nat) (hj : j<16) :
      drop (replace (passes x 3) (n+13) v) n j=replace (written z) 13 v j := by
    rw [drop,replace,replace,a j hj];simp
  constructor
  · rw [stream,Rail.agree e,transfer]
  funext j
  rw [drop,replace,if_neg (by omega)]
  exact congrFun r j

theorem forced (h : Loaded x n i (input s)) (v : Bool) :
    Contact.Ready (replace (passes x 3) (n+13) v) (n+16) (label v) s :=
  fromSignal (generate h).1 (generate h).2 v

theorem ordinary (h : Loaded x n i (input s)) :
    Contact.Ready (passes x 3) (n+16) (label (i == 0)) s := by
  have e : replace (passes x 3) (n+13) (i == 0)=passes x 3 := by
    funext j;rw [replace];split
    · subst j;exact (contact h).symm
    rfl
  exact e ▸ forced h (i == 0)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Dispatch
