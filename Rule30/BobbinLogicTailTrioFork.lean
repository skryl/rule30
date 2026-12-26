import Rule30.BobbinLogicTailTrioReissue

/-! Two uses of the aged output. Either the computed population
enters a permanent mode or it returns to the addressable unary
encoding and the computed finite control selects another transition. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Echo
open Drift (Sends convert realizes)
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {h k : Nat}

theorem perpetual (T : Control.Table h k) (q : Word) (b : Bool) (x : Nat) :
    let a := seed T q command.rear command.cursor (5*x+digit (index b))
    ∀j,read a (stamp a (duration k+12*j)) = showAt b (Factor.eval (T q b).op x) j := by
  have e := source T q command.rear command.cursor b x
  dsimp only at e ⊢
  rw [Fifo.exact] at e
  intro j
  rw [Fifo.exact,turns.add,e]
  exact sustained b _ j

def upgrade := Tail.jump ++ Trio.grow

theorem restoreUnit : Sends upgrade [2] upgrade (rep unit 5) :=
  Tail.five.thenRun (Scale.copies Trio.transfer 5)

def resume (q : Word) (v : Tape) :=
  convert upgrade (upgrade.tail ++ [0]) (rep unit 3 ++ (Control.guard q).load v)

theorem rebuild (q : Word) (v : Tape) (x : Nat) :
    turns (⟨3,packet x ++ resume q v⟩ : State) 55 = Control.state q v x := by
  have c := Sends.join (Scale.copies restoreUnit x)
    (realizes upgrade (upgrade.tail ++ [0]) (rep unit 3 ++ (Control.guard q).load v) rfl)
  have a := Scale.closes (p:=3) (q:=0) (i:=upgrade) (a:=packet x ++ resume q v)
    (congrArg (List.cons 3) c.1)
  have e : rep (rep unit 5) x ++ (rep unit 3 ++ (Control.guard q).load v) =
      (Control.state q v x).ones := by
    change _ = rep unit (5*x+3) ++ (Control.guard q).load v
    rw [rep.add,rep.mul,List.append_assoc]
  exact a.trans (congrArg (fun u => (⟨0,u⟩ : State)) (c.2.trans e))

def dispatch (T : Control.Table h k) (q : Word) (v : Tape) :=
  seed T q (fun i => resume (T q i).next v) (fun _ => 3)

def period (k : Nat) := duration k + 55

theorem handoff (T : Control.Table h k) (q : Word) (v : Tape) (b : Bool) (x : Nat) :
    let a := dispatch T q v (5*x+digit (index b))
    read a (stamp a (period k)) =
      Control.state (T q b).next v (Factor.eval (T q b).op x) := by
  have e := source T q (fun i => resume (T q i).next v) (fun _ => 3) b x
  dsimp only at e ⊢
  rw [Fifo.exact] at e
  rw [Fifo.exact,period,turns.add,dispatch,e,rebuild]

variable {T : Control.Table h k} {n : Nat} {q r w : Word}
variable {b : Bool} {x y : Nat} {f g : Pair} {u v : Tape}

theorem continueWith (c : Control.Chain T n f g)
    (j : Control.Runs T n (T q b).next (Factor.eval (T q b).op x) r y w)
    (l : Sends (trace w) u (trace w) v) :
    let a := dispatch T q (f.load u) (5*x+digit (index b))
    read a (stamp a (period k+100*Control.period h k*n)) =
      Control.state r (g.load v) y := by
  have e := handoff T q (f.load u) b x
  dsimp only at e ⊢
  rw [Fifo.exact] at e
  rw [Fifo.exact,turns.add,e]
  exact c.execute j l

theorem scheduled (m : Nat) (d : Word)
    (j : Control.Runs T m (T q b).next (Factor.eval (T q b).op x) r y w) :
    let a := dispatch T q ((Control.supply T m).load (d.map code)) (5*x+digit (index b))
    read a (stamp a (period k+100*Control.period h k*m)) =
      Control.state r (d.map code) y := by
  have e := continueWith (Control.sufficient T m) j (preserve w d)
  rw [show Control.empty.load (d.map code)=d.map code from List.append_nil _] at e
  exact e

def sample : Control.Table 1 0 := fun q i =>
  if q.headD false then ⟨[i],rfl,⟨⟨0,1,0⟩,3⟩,by decide⟩
  else ⟨[i],rfl,⟨⟨1,0,0⟩,1⟩,by decide⟩

/-- Equal computed populations, different clocks thereafter. -/
theorem modes (b : Bool) (x : Nat) :
    let a := seed sample [false] command.rear command.cursor (5*x+digit (index b))
    ∀j,read a (stamp a (346+12*j)) = showAt b (2*x+1) j :=
  perpetual sample [false] b x

def second (b : Bool) (z : Nat) := if b then 6*z+3 else 4*z+1

/-- The next step sees the same digit and the same quotient.
Only the state reconstructed from the aged strip chooses its scale. -/
theorem sameInput (b : Bool) (z : Nat) :
    let a := dispatch sample [false] ((Control.supply sample 1).load [])
      (5*(5*z)+digit (index b))
    read a (stamp a 901) = Control.state [true] [] (second b z) := by
  have h : Control.Runs sample 1 (sample [false] b).next
      (Factor.eval (sample [false] b).op (5*z)) [true] (second b z)
      (Control.phases [b] 0 true ++ []) := by
    have e : Factor.eval (sample [false] b).op (5*z)=5*(2*z)+digit (index true) := by
      change 2*(5*z)+1=5*(2*z)+1
      omega
    have d : second b z=Factor.eval (sample [b] true).op (2*z) := by
      cases b
      · change 4*z+1=2*(2*z)+1
        omega
      change 6*z+3=3*(2*z)+3
      omega
    rw [e,d,show (sample [false] b).next=[b] from rfl]
    exact .more (b:=true) (x:=2*z) rfl
      (by rw [show (sample [b] true).next=[true] by cases b <;> rfl]; exact .done rfl)
  exact scheduled 1 [] h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Echo
