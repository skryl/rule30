import Rule30.BobbinRelayRailFifteenBranchPickFlipResetRead

/-!
A concrete diagnostic at every return. The test writes a bit a.
If a is high, the next table increments the register. If it is
low, the table holds zero. Consequently the next test writes !a.
The program is periodic, and the time and site formulas are the
same in the ordinary and one-cell diagnostic runs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset.Loop
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def update : Machine.Table := fun b => (b,if b then 2 else 1)
def program (i : Nat) : Order := if i%2=0 then .change update else .test
def event (j : Nat) := 2*j+1
def tick (j : Nat) := clock program (event j)
def cell (j : Nat) := site program (event j)

theorem exterior : ∃m p,0<p ∧ ∀ b,Repeats (seed b program) m p := by
  apply common (j:=0) (k:=2) (by decide)
  intro i;unfold program
  rw [show (0+2+i)%2=(0+i)%2 by omega]

theorem first (j : Nat) : program (2*j)=.change update := if_pos (by omega)
theorem test (j : Nat) : program (event j)=.test := if_neg (by unfold event;omega)

theorem safe (j : Nat) (v : Machine.Store) : (program j).ok v := by
  unfold program
  split
  · simp only [Order.ok,Machine.amount,update]
    cases v.1 <;> simp
  exact True.intro

theorem any (j k : Nat) (v : Machine.Store) : Legal program j v k :=
  fun _ _ => safe _ _

theorem effect (a : Bool) : (Order.change update).apply (a,0)=(a,a.toNat) := by
  cases a <;> rfl

theorem peak (b : Bool) (j : Nat) :
    result program 0 (b,0) (event j)=
      (Short.Growth.Repeat.toggle b j,(Short.Growth.Repeat.toggle b j).toNat) := by
  induction j with
  | zero => exact effect _
  | succ j ih =>
    rw [show event (j+1)=event j+1+1 by unfold event;omega,result,Nat.zero_add,
      show event j+1=2*(j+1) by unfold event;omega,first,
      show 2*(j+1)=event j+1 by unfold event;omega,result,Nat.zero_add,test,ih,
      Short.Growth.Repeat.toggle]
    cases Short.Growth.Repeat.toggle b j <;> rfl

theorem signal (b : Bool) (j : Nat) :
    run (RingScan.row (seed b program)) (tick j) (cell j)=Short.Growth.Repeat.toggle b (j+1) := by
  rw [tick,cell,writes (any _ _ _) (test _),count,peak,Short.Growth.Repeat.toggle]
  cases Short.Growth.Repeat.toggle b j <;> rfl

theorem stride (j : Nat) :
    cursor program (event (j+1))=cursor program (event j)+4689 ∧
    depth program (event (j+1))=depth program (event j)+469 := by
  obtain ⟨a,b⟩ := endStep program 0 (event j)
  obtain ⟨c,d⟩ := endStep program 0 (event j+1)
  rw [Nat.zero_add,test,Order.width] at a
  rw [Nat.zero_add,test,Order.cost] at b
  have g : program (event j+1)=.change update := by
    rw [show event j+1=2*(j+1) by unfold event;omega,first]
  rw [Nat.zero_add,g,Order.width] at c
  rw [Nat.zero_add,g,Order.cost] at d
  unfold cursor depth
  rw [show event (j+1)=event j+1+1 by unfold event;omega]
  omega

theorem causal (b a : Bool) (j : Nat) :
    tick j<tick (j+1) ∧
    run (Rec.trial (RingScan.row (seed b program)) (tick j) (cell j) a)
      (tick (j+1)-tick j) (cell (j+1))=(!a) := by
  have g : program (event j+1)=.change update := by
    rw [show event j+1=2*(j+1) by unfold event;omega,first]
  have k : program (event j+1+1)=.test := by
    rw [show event j+1+1=event (j+1) by unfold event;omega,test]
  have t := bounds program (event j)
  obtain ⟨s,u⟩ := stride j
  have h := forceNext (b:=b) (any _ _ _) (test j) a (k:=1) (any _ _ _) k
    (room program (event j)) (room program (event (j+1)))
    (by simp only [spent,g,Order.cost];omega) (by unfold room;omega)
    (by simp only [distance,g,Order.width];unfold room;omega)
  dsimp only at h
  have e : (a.toNat==0)=(!a) := by cases a <;> rfl
  simp only [spent,distance,result,Nat.add_zero,g,Order.cost,Order.width,effect,e] at h
  unfold tick cell site clock port
  rw [u,s]
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset.Loop
