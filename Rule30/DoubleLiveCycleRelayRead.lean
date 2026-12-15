import Rule30.DoubleLiveCycleRelay

/-!
Read both registers, the seven-label instruction, its zero flag
and delay without the auxiliary ray. Every nonterminal command
takes one tick. The terminal test writes the direction used at
the start of the next leg.
-/
namespace Rule30.Two.LiveCycle.Relay
open Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame add)

def state (n : Nat) (o : Bool) (s : Nat) :=
  late (Stop.report (layout n) 0 (.move 0 o s))

def read (n : Nat) (x : Row) := state n (x (tap n)) ((layout n).measure x 0)
def cost (n : Nat) (x : Row) := if x (tap n+2) then gap n else 1
def target (n : Nat) (o : Bool) (s : Nat) := o ^^ decide (s=last n)
def age (n s : Nat) := if s=last n then first n else s+1

variable {n s : Nat} {o : Bool} {x : Row}

theorem Arm.readback (h : Arm n o s x) : read n x=state n o s := by
  rw [read,h.dir,Stop.live_read _ h.live]

theorem Arm.running (h : Arm n o s x) : ¬stopped program (read n x) := by
  rw [h.readback]
  cases o <;> cases a : Stop.odd (s-(layout n).start 0) <;>
    simp [stopped,state,program,late,cycling,Stop.report,Stop.state,a]

theorem Arm.zero (h : Arm n o s x) (e : (read n x).pc=.drain ∨
    ∃ b, (read n x).pc=.back b) :
    x (tap n+2)=decide ((if o then (read n x).x else (read n x).y)=0) := by
  rw [h.readback] at e ⊢
  rw [h.write.1]
  have b : (layout n).start 0≤s := h.lo
  have c : s≤(layout n).finish 0 := h.hi
  have d := (layout n).size 0
  unfold last
  cases o <;> cases a : Stop.odd (s-(layout n).start 0) <;>
    simp [state,late,cycling,Stop.report,Stop.state,a] at e ⊢ <;>
    simp [Stop.odd] at a <;> omega

theorem Arm.source (h : Arm n o s x) (b : n%2=1) :
    step program (state n o s)=state n (target n o s) (age n s) := by
  let p := Stop.Visit.move 0 o s
  have g : Ring n p (Stop.row (layout n) 0 p) 0 := by
    refine ⟨h.valid,?_⟩
    intro i _
    rw [view,Int.zero_add]
  rw [state,g.again b]
  unfold p
  by_cases e : s=last n
  · have t : s=(layout n).finish 0 := e
    rw [Stop.next,if_pos t,age,if_pos e,target,decide_eq_true e]
    cases o <;> rfl
  have t : s≠(layout n).finish 0 := e
  rw [Stop.next,if_neg t,age,if_neg e,target,decide_eq_false e,Bool.xor_false];rfl

theorem Arm.advance (h : Arm n o s x) :
    0<cost n x ∧ Arm n (target n o s) (age n s) (frame x (cost n x)) := by
  rw [cost,h.write.1,age,target]
  by_cases e : s=last n
  · subst s
    have b := bounds n
    simp only [decide_true,if_true,Bool.xor_true]
    exact ⟨by unfold gap;omega,h.turn⟩
  simp only [decide_eq_false e,if_neg e,Bool.xor_false,Bool.false_eq_true,if_false]
  exact ⟨by decide,h.move (Nat.lt_of_le_of_ne h.hi e)⟩

theorem Arm.instruction (h : Arm n o s x) (b : n%2=1) :
    let y := frame x (cost n x)
    read n y=step program (read n x) ∧ y (tap n)=frame x 1 (tap n) ∧
      y (tap n+2)=decide (age n s=last n) := by
  dsimp only
  rw [h.readback,h.source b,h.advance.2.readback,h.advance.2.dir,h.write.2,
    h.advance.2.write.1]
  exact ⟨rfl,rfl,rfl⟩

theorem launch_X (n : Nat) : state n true (first n)=⟨.drain,n,0⟩ := by
  rw [state,show Stop.Visit.move 0 true (first n)=start n 0 from rfl,start_report]
  rfl

theorem launch_Y (b : n%2=1) : state n false (first n)=⟨.back false,0,n⟩ := by
  simp [state,first,late,cycling,Stop.report,Stop.state,Stop.odd,(layout n).size,
    Nat.add_sub_cancel_left,b]
  exact ⟨b,rfl⟩

theorem cycles (i j : Nat) (u : enabled (port i j)) (k : Nat) :
    let n := i+j
    let z := view (port i j) (edge i j)
    let x := frame z (period n*(2*k))
    let y := frame x (period n)
    Arm n true (first n) x ∧ Arm n false (first n) y ∧
      read n x=⟨.drain,n,0⟩ ∧ read n y=⟨.back false,0,n⟩ := by
  have a := (of_ring (waiting i j)).repeat k
  exact ⟨a,a.half,a.readback.trans (launch_X _),a.half.readback.trans
    (launch_Y ((choice i j).1.mp u))⟩

end Rule30.Two.LiveCycle.Relay
