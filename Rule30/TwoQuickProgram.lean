import Rule30.TwoQuickBoard

/-!
The first Y test determines whether each X unit pays one or three
Y units. At X exhaustion, the machine transfers all of Y back to X.
The final loop computes parity by decrementing X to zero.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

inductive PC where
  | start
  | first
  | transfer (slow : Bool)
  | pay (slow : Bool)
  | pay2
  | pay3
  | back
  | restore
  | last (parity : Bool)
  | sink
  | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .start => .decY .first (.transfer true)
  | .first => .incY (.transfer false)
  | .transfer v => .decX (.pay v) .back
  | .pay v => .incY (if v then .transfer true else .pay2)
  | .pay2 => .incY .pay3
  | .pay3 => .incY (.transfer false)
  | .back => .decY .restore (.last false)
  | .restore => .incX .back
  | .last p => .decX (.last (!p)) (if p then .sink else .stop)
  | .sink => .decX .sink .sink
  | .stop => .halt

def source (x y : Nat) : Config PC := ⟨.start,x,y⟩
def current (w : Stock) (n : Nat) (v : Bool) := w.total v-gain v n
def down (w : Stock) (n : Nat) (v : Bool) : Config PC := ⟨.transfer v,n,current w n v⟩
def up (w : Stock) (m e : Nat) (v : Bool) : Config PC :=
  ⟨.back,w.total v-amount v m e,amount v m e⟩

inductive View : Config PC → Row → Prop where
  | start (x y : Nat) : View (source x y) (board x y)
  | first (x y : Nat) (e : Bool) (z : mode y e=false) :
      View ⟨.first,x,y-1⟩ (changed x y e)
  | down {r w n v} (a : Forward r w n v) : View (down w n v) r
  | pay {r w n v} (a : Forward r w (n+1) v) :
      View ⟨.pay v,n,current w (n+1) v⟩ (run r 60)
  | pay2 {r w n} (a : Forward r w (n+1) false) :
      View ⟨.pay2,n,current w (n+1) false+1⟩ (run r 160)
  | pay3 {r w n} (a : Forward r w (n+1) false) :
      View ⟨.pay3,n,current w (n+1) false+2⟩ (run r 260)
  | up {r w m e v} (a : Back r w m e v) : View (up w m e v) r
  | restore {r w m e v} (a : Back r w m e v) (l : amount v m e≠0) :
      View ⟨.restore,w.total v-amount v m e,amount v m e-1⟩ (run r 300)
  | last {r n p} (a : Ready (countdown n) p r) :
      View ⟨.last p,n,0⟩ r
  | sink {r} (a : ∀ t, ¬watch.fires (run r t)) : View ⟨.sink,0,0⟩ r
  | stop {r} (a : watch.eventually r) : View ⟨.stop,0,0⟩ r

def branch (x y : Nat) (e : Bool) : Config PC :=
  ⟨.transfer (mode y e),x,y-1+(!(mode y e)).toNat⟩

theorem entered (x y : Nat) (e : Bool) : View (branch x y e) (entry x y e) := by
  have h := View.down (opening x y e).2
  rw [down,current,total,Nat.add_sub_cancel] at h
  exact h

theorem paid {r : Row} {w : Stock} {n : Nat} {v : Bool} (a : Forward r w (n+1) v) :
    View ⟨.transfer v,n,current w (n+1) v+1+2*(!v).toNat⟩ (run r 480) := by
  have g := View.down a.next.2
  have l := a.fit
  rw [gain_succ] at l
  have t : current w n v=current w (n+1) v+1+2*(!v).toNat := by
    unfold current;rw [gain_succ];omega
  rw [down,t] at g
  exact g

theorem restored {r : Row} {w : Stock} {m e : Nat} {v : Bool}
    (a : Back r w m e v) (l : amount v m e≠0) :
    ∃ t, (t=480 ∨ t=720) ∧ Silent r t ∧
      View ⟨.back,w.total v-amount v m e+1,amount v m e-1⟩ (run r t) := by
  obtain ⟨t,i,j,d,s,f,y⟩ := a.next l
  have u := View.up f
  have z := a.fit
  rw [up,show w.total v-amount v i j=w.total v-amount v m e+1 by omega,
    show amount v i j=amount v m e-1 by omega] at u
  exact ⟨t,d,s,u⟩

theorem exit {r : Row} {p : Bool} (a : Ready (countdown 0) p r) :
    View ⟨if p then .sink else .stop,0,0⟩ (run r 11) := by
  cases p with
  | false =>
    apply View.stop
    exact ⟨66,by rw [← run_add,a.pulse];exact ⟨rfl,rfl⟩⟩
  | true =>
    apply View.sink
    intro t
    rw [← run_add,a.pulse]
    exact fun f => absurd f.2 (by decide)

end Rule30.Two.Quick
