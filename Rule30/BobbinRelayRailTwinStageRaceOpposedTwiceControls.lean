import Rule30.BobbinRelayRailTwinStageRaceOpposedTwicePhysical

/-!
At a common first site the orbit tests J=1 and writes its
complement. At a later fixed pair it writes the test J=0.
The three-way output depends on both generated controls.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x : Tape} {n i j r : Nat} {a : Bool}

theorem upstream (x : Tape) (n t : Nat) :
    ∀k<far n,steps (source x n) (555+t) k=steps x t k := by
  have e : ∀k<far n,source x n k=passes x 555 k := fun _ l => if_pos l
  intro k l
  rw [through e _ _ l,steps_add,cancel]

theorem first (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    start x n 1=true ∧ Rule30.run (start x n) 1 2=(j==1) ∧
    Rule30.run (start x n) 2 2=(j != 1) := by
  have e := Bridge.root (ready hn p h d)
  have z : ((j-1==0) && !(j==0))=(j==1) := by cases j <;> simp
  rw [z,trace,steps,RingScan.recover,trace] at e
  have u : state (push (source x n)) (far n)=hot := (List.cons.inj (List.cons.inj e).2).1
  have w : state (push (push (source x n))) (far n)=
      (if (j==1) then hot else cold) := (List.cons.inj e).1
  have r : far n=far n-1+1 := by unfold far;omega
  have y : steps (source x n) 0 (far n-1)=true := by
    rw [←forward_tick (source x n) (far n-1) 0,←r]
    exact (congrArg Carry.bit u).trans rfl
  have v : steps (source x n) 1 (far n-1)=(j==1) := by
    rw [←forward_tick,←r]
    change (state (push (push (source x n))) (far n)).bit=_
    rw [w]
    cases (j==1) <;> rfl
  rw [start]
  refine ⟨?_,?_,?_⟩
  · exact ((congrArg (Rule30.run (shift (row (source x n)) (far n)) 0)
      (show (1:Int)=↑(0:Nat)+↑(far n)-↑(far n-1) by omega)).trans
      (physical _ _ _ _)).trans y
  · rw [show (2:Int)=↑(1:Nat)+↑(far n)-↑(far n-1) by omega,physical]
    exact v
  rw [show (2:Int)=↑(2:Nat)+↑(far n)-↑(far n) by omega,physical]
  exact (congrFun (controlWord hn p h d) 0).trans (Drain.firstBit _)

theorem second (hn : 2≤n) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    Rule30.run (start x n) 555 5648=true ∧
    Rule30.run (start x n) 556 5649=(j==0) ∧
    Rule30.run (start x n) 557 5649=(j==0) ∧
    Rule30.run (start x n) 557 5648=(j==0) := by
  have z : n=n-1+1 := by omega
  have v : Joint (steps x 2) (n-1+1) i j a := by rw [←z];exact h
  obtain ⟨q,w⟩ := contact v
  have f := Keep.select h d
  rw [start]
  refine ⟨?_,?_,?_,?_⟩
  · rw [show (5648:Int)=↑(555:Nat)+↑(far n)-↑(n-1) by unfold far;omega,physical]
    exact (upstream x n 0 _ (by unfold far;omega)).trans q
  · rw [show (5649:Int)=↑(556:Nat)+↑(far n)-↑(n-1) by unfold far;omega,physical]
    exact (upstream x n 1 _ (by unfold far;omega)).trans w
  · rw [show (5649:Int)=↑(557:Nat)+↑(far n)-↑n by unfold far;omega,physical]
    exact (upstream x n 2 _ (by unfold far;omega)).trans
      ((congrFun f 0).trans (Keep.firstBit _))
  rw [show (5648:Int)=↑(557:Nat)+↑(far n)-↑(n+1) by unfold far;omega,physical]
  exact (upstream x n 2 _ (by unfold far;omega)).trans
    ((congrFun f 1).trans (by cases (j==0) <;> rfl))

theorem live (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    let y := start x n
    output i j=choose i (Rule30.run y 2 2) (Rule30.run y 557 5649) := by
  dsimp only
  rw [(first hn p h d).2.2,(second hn h d).2.2.1]
  cases j with
  | zero => rfl
  | succ j => cases j <;> rfl

theorem stableStock :
    drop (Drain.stock Drain.base) 268=Drain.stock Drain.base := by
  rw [Drain.stock,Drain.loadBase]
  conv => lhs;rw [Drain.copies,Guard.Stable.unpack (Guard.Stable.part Drain.locked 2),Rec.tail]

theorem westFixed (x : Tape) (n r : Nat) :
    start x n (-↑r)=Drain.stock Drain.base r := by
  rw [start,shift,RingScan.row,if_neg (by omega),
    show (-(-↑r-↑(far n):Int)).toNat=far n+r by omega]
  have e : drop (source x n) (far n)=Drain.stock Drain.base := Rec.tail _ _ _
  exact congrFun e r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
