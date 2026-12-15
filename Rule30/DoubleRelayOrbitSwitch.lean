import Rule30.DoubleRelayOrbit

/-!
Any bit position of X can serve as a full-orbit switch. At tick 11i+2
the two rows for X and X XOR 2^i are one bit apart. Whenever a borrow
reaches digit i the same statement holds one tick later, on the
restored digit. The result includes the stationary receiver and tails.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Routing.Op Feedback Feedback.Five

variable {x u y : Row} {q : Bool} {a k i : Nat} {e : Cut}

theorem atTick (x : Row) (i : Nat) (e : Cut) :
    edited x i e (tick i e)=changed x i e := by
  rw [edited,if_neg (by omega),Nat.sub_self]
  rfl

private theorem sameBit (a i : Nat) :
    bit (a ^^^ 2^(i+1))=bit a ∧ (a ^^^ 2^(i+1))/2=(a/2 ^^^ 2^i) := by
  have p : 2^(i+1)%2=0 := by rw [Nat.pow_succ];simp
  constructor
  · simp [bit,p]
  rw [Nat.xor_div_two,Nat.pow_succ,Nat.mul_div_cancel _ (by decide)]

private theorem carry (h : e=.restored → q=true ∧ 2^(i+1) ∣ a) :
    e=.restored → borrow q (bit a)=true ∧ 2^i ∣ a/2 := by
  intro he
  obtain ⟨r,u,b⟩ := h he
  rw [Nat.pow_succ,show 2^i*2*u=2^i*u*2 by rw [Nat.mul_right_comm]] at b
  rw [b,r,Nat.mul_div_cancel _ (by decide)]
  exact ⟨by simp [borrow,bit],⟨u,rfl⟩⟩

theorem switch (a0 : Armed x a k y q) (b0 : Armed u (a ^^^ 2^i) k y q)
    (h : East x u) (j : i<k) (ok : e=.restored → q=true ∧ 2^i ∣ a) :
    changed x i e=run u (tick i e) := by
  induction i generalizing a k x u q with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      have v := b0.1
      have g : bit (a ^^^ 2^0)=(!bit a) ∧ (a ^^^ 2^0)/2=a/2 := by
        simp [bit,Nat.xor_div_two]
      rw [tape,g.1,g.2] at v
      rw [changed,show tick 0 e=e.date by simp [tick],
        show site 0 e=e.date-1 by simp [site]]
      exact digitPair (d:=bit a) (y:=tape (a/2) k y) a0.1 v h a0.2 (fun he => (ok he).1)
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨g,r⟩ := sameBit a i
      have t := a0.first.2.2.2.2.2
      have l := b0.first.2.2.2.2.2
      rw [g,r] at l
      have v := b0.1
      rw [tape,g,r] at v
      have m := nextEast (d:=bit a) (y:=tape (a/2) k y) a0.1 v h
      have z := ih t l m (by omega) (carry ok)
      have f : tail (edited x (i+1) e) (tick i e)=tail (run u) (tick i e) := by
        rw [tailStep,atTick,tailRun,z]
      funext s
      have w := congrFun f (s+7)
      rw [tail,tail,show 11+tick i e=tick (i+1) e by unfold tick;omega,
        atTick,show s+7-7=s by omega] at w
      exact w

theorem initial (r : Branch) (a b l : Nat) (y : Row) (j : i<k)
    (ok : e=.restored → 2^i ∣ a) :
    changed (start r a k b l y) i e=run (start r (a ^^^ 2^i) k b l y) (tick i e) := by
  apply switch (loaded r a k b l y) (loaded r (a ^^^ 2^i) k b l y) _ j (fun h => ⟨rfl,ok h⟩)
  intro s hs
  simp only [start,if_neg (show ¬s<0 by omega)]

theorem seedSwitch (r : Branch) (a b l : Nat) (j : i<k) (ok : e=.restored → 2^i ∣ a) :
    switched r a k b l i e=run (seed r (a ^^^ 2^i) k b l) (tick i e) := by
  funext s
  have v := congrFun (initial r a b l (endTape k l) j ok) (s-offset k l)
  unfold switched seed core Recurrent.toggle
  rw [Recurrent.translate,Recurrent.translate,←v]
  unfold changed Recurrent.toggle
  split <;> split <;> first | rfl | omega

theorem boardSwitch (r : Branch) (a b l : Nat) (j : i<k) (ok : e=.restored → 2^i ∣ a) :
    revised r a k b l i e=run (board r (a ^^^ 2^i) k b l) (tick i e) := by
  rw [position,seedSwitch _ _ _ _ j ok]
  funext s
  unfold board Receiver.board Handoff.board Wall.place
  rw [Recurrent.translate]

theorem boardSite (r : Branch) (a b l : Nat) (j : i<k) (ok : e=.restored → 2^i ∣ a)
    (s : Int) :
    run (board r (a ^^^ 2^i) k b l) (tick i e) s ≠ run (board r a k b l) (tick i e) s ↔
      s=6*↑(size k l)+(offset k l+site i e) := by
  rw [←boardSwitch r a b l j ok,revised,Recurrent.toggle_one]

theorem future (r : Branch) (a b l : Nat) (j : i<k) (ok : e=.restored → 2^i ∣ a)
    (t : Nat) :
    run (revised r a k b l i e) t=run (board r (a ^^^ 2^i) k b l) (tick i e+t) := by
  rw [boardSwitch r a b l j ok,run_add]

end Rule30.Two.SignedRelay.Restore.Orbit
