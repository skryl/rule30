import Rule30.CouplerStripeSelectBankVotePivotStamp

/-! At an update the scanner reads offset −13 and
complements it. That output reaches the next marker inverted
and the next update's data input in its written polarity. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

open Carrier (ray)

structure Route (x : Row) (s t u f g : Nat) (v : Bool) : Prop where
  scan : Depth.Scan (right x s) true 6 false
  input : Depth.data (right x s) 6=(!v)
  read : ray (right x s) 6 (-1)=(!v)
  pulse : ray (right x s) 9 5=v
  written : Depth.data (right x (s+9)) 6=v
  address : Depth.data (right x t) 6=(!v)
  clear : ∀i : Int,-12≤i → i<0 → right x t i=false
  used : ray (right x u) 6 (-1)=v
  toAddress : Depth.Carries (right x (s+9)) 6 f true
  toUpdate : Depth.Carries (right x (s+9)) 6 g false

abbrev History (x : Row) (n : Nat) (v : Bool) :=
  Route x (turn n) (ask n) (turn (n+1)) 32759 65527 v

variable {x : Row} {c : Bool}

theorem scan (h : State x true c) : Depth.Scan x true 6 false := by
  refine Triple.depth (ready h) ⟨by decide,h.phase,?_,by intro e;omega⟩
  intro i l u
  change -12<i at l
  exact (h.fixed _ (by omega)).trans (Depth.origin _ _ u)

theorem read (h : State x true c) : ray x 6 (-1)=c := by
  have u := (scan h).fetched
  rw [show Depth.data x 6=c from h.payload,Depth.bit,show Depth.odd 6=false by decide,
    Bool.xor_false] at u
  exact u

theorem write (h : State x true c) : Depth.data (right x 9) 6=(!c) := by
  have u := (scan h).written
  rw [Depth.result,show Depth.data x 6=c from h.payload,Bool.xor_false,Bool.xor_true] at u
  exact u

theorem toAddress (n : Nat) : turn n+9+32759=ask n := by
  exact (Nat.add_assoc (turn n) 9 32759).trans (Nat.add_assoc (65536*n) 32768 32768)

theorem toUpdate (n : Nat) : turn n+9+65527=turn (n+1) := by
  exact (Nat.add_assoc (turn n) 9 65527).trans
    ((Nat.add_right_comm (65536*n) 32768 65536).trans
      (congrArg (fun a : Nat => a+32768) (Nat.mul_succ 65536 n).symm))

theorem transport {s t u : Nat} {b d : Bool} (e : s+u=t)
    (h : Depth.data (right x s) 6=b) (g : Depth.data (right x t) 6=(b ^^ d)) :
    Depth.Carries (right x s) 6 u d := by
  apply Depth.retain
  rw [←Switch.Register.add,e,g,h]

theorem build {s t u f g : Nat} {v : Bool}
    (a : State (right x s) true (!v)) (b : State (right x t) false (!v))
    (p : State (right x u) true v) (i : s+9+f=t) (j : s+9+g=u) :
    Route x s t u f g v := by
  have e : Depth.data (right x t) 6=(!v) := b.payload
  have d := write a
  rw [←Switch.Register.add,Bool.not_not] at d
  refine ⟨scan a,a.payload,read a,?_,d,e,?_,read p,?_,?_⟩
  · have y := Depth.align (right x s) 6 3
    rw [←Switch.Register.add] at y
    exact y.symm.trans d
  · intro k l w
    exact (common b plain _ l).trans (Depth.origin _ _ w)
  · exact transport (d:=true) i d (e.trans (Bool.xor_true _).symm)
  have z : Depth.data (right x u) 6=v := p.payload
  exact transport (d:=false) j d (z.trans (Bool.xor_false _).symm)

theorem history (h : State x false c) (n : Nat) : History x n (Depth.bit c n) := by
  have p := atTurn h (n+1)
  rw [Depth.nextBit,Bool.not_not] at p
  exact build (atTurn h n) (atAsk h n) p (toAddress n) (toUpdate n)

end Rule30.WriteChain.Select.Bank.Vote.Pivot
