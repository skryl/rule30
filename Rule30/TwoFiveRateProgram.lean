import Rule30.TwoFiveRateFlight

/-!
The two transfer rates are reached by the two exits of the first
DECY. Both arms rejoin the same Y parity loop. Each positive Y test
there restores one X unit.
-/
namespace Rule30.Two.Feedback.Five.Rate

inductive PC where
  | start
  | transfer (fast : Bool)
  | credit (fast : Bool)
  | extra
  | back (odd : Bool)
  | restore (odd : Bool)
  | sink
  | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .start => .decY (.transfer true) (.transfer false)
  | .transfer b => .decX (.credit b) (.back false)
  | .credit b => .incY (if b then .extra else .transfer false)
  | .extra => .incY (.transfer true)
  | .back p => .decY (.restore p) (if p then .sink else .stop)
  | .restore p => .incX (.back (!p))
  | .sink => .decY .sink .sink
  | .stop => .halt

def source (x y : Nat) : Config PC := ⟨.start,x,y⟩

def down (w : Stock) (n : Nat) (b : Bool) : Config PC := ⟨.transfer b,n,current w n b⟩

def up (w : Stock) (m e : Nat) (b p : Bool) : Config PC :=
  ⟨.back p,w.total b-amount b m e,amount b m e⟩

inductive View : Config PC → Row → Prop where
  | start (x y : Nat) : View (source x y) (fixed x y)
  | down {v k w n b} (a : Forward v k w n b) : View (down w n b) v
  | credit {v k w n b} (a : Forward v k w (n+1) b) :
      View ⟨.credit b,n,current w (n+1) b⟩ (run v 5)
  | extra {v k w n} (a : Forward v k w (n+1) true) :
      View ⟨.extra,n,current w (n+1) true+1⟩ (run v 6)
  | up {v k w m e b p} (a : Back v k w m e b p) : View (up w m e b p) v
  | restore {v k w m e b p} (a : Back v k w m e b p) (l : amount b m e≠0) :
      View ⟨.restore p,w.total b-amount b m e,amount b m e-1⟩ (run v 5)
  | sink {v x} (a : ∀ t, ¬detector.fires (run v t)) : View ⟨.sink,x,0⟩ v
  | stop {v x} (a : detector.eventually v) : View ⟨.stop,x,0⟩ v

theorem entered (x y : Nat) (edit : Bool) :
    View ⟨.transfer (rate y edit),x,y-1⟩ (entry x y edit) := by
  have g := View.down (opening x y edit).2.1
  rw [down,current,total,Nat.add_sub_cancel] at g
  exact g

theorem credit {v : Row} {k n : Nat} {w : Stock} {b : Bool}
    (a : Forward v k w (n+1) b) :
    View ⟨.transfer b,n,current w (n+1) b+1+b.toNat⟩ (run v 52) := by
  have g := View.down a.next
  have l := a.fits
  rw [pay] at l
  have t : current w n b=current w (n+1) b+1+b.toNat := by unfold current;rw [pay];omega
  rw [down,t] at g
  exact g

theorem restore {v : Row} {k m e : Nat} {w : Stock} {b p : Bool}
    (a : Back v k w m e b p) (l : amount b m e≠0) :
    View ⟨.back (!p),w.total b-amount b m e+1,amount b m e-1⟩ (run v 52) := by
  obtain ⟨i,j,f,y⟩ := a.next l
  have u := View.up f
  have z := a.fits
  rw [up,show w.total b-amount b i j=w.total b-amount b m e+1 by omega,
    show amount b i j=amount b m e-1 by omega] at u
  exact u

theorem exit {v : Row} {k m e : Nat} {w : Stock} {b p : Bool}
    (a : Back v k w m e b p) (l : amount b m e=0) :
    View ⟨if p then .sink else .stop,w.total b,0⟩ (run v 5) := by
  have s (t : Nat) : detector.fires (run (run v 5) t) ↔
      5+t=date (ret w m e) k ∧ p=false := by
    rw [← run_add,a.ready.signal,done _ _ _ _ _ l]
  cases p with
  | false =>
    apply View.stop
    refine ⟨date (ret w m e) k-5,?_⟩
    rw [s]
    exact ⟨by unfold date Device.turns;omega,rfl⟩
  | true =>
    apply View.sink
    intro t g
    exact absurd ((s t).mp g).2 (by decide)

end Rule30.Two.Feedback.Five.Rate
