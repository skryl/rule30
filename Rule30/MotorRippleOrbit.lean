import Rule30.MotorRippleChain

/-!
There are two uses of the moving guard. On the plain 101-periodic
background the steps run forever. On the Echo launch the same steps
run up to the programmed return, with exactly the same physical reads.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
open Rotor.Front.Pair
open Ruler (frame)
open Grow (commands value input launch one_cell rounds writeTime slot)

def line (b : Bool) := source commands (value b)
def length (q : Nat) := 82*rounds q

private theorem clean : Compass.Ends commands 0 := fun _ _ => rfl

theorem plain (b : Bool) :
    (∀ i<0, line b i=Compass.stock 0 i) ∧ ∀ i≥430, line b i=false := by
  constructor
  · intro i hi
    rw [line,source,if_neg (by omega)]
    exact Compass.fixed clean _ _ (by omega)
  intro i hi
  apply source.right
  have e : Compass.gap (extent (value b))=399 := by cases b <;> decide
  omega

private theorem unaltered : Compass.full false (line true)=line true := by
  funext i
  rw [Compass.full]
  split
  · rename_i low
    rw [(plain true).1 _ low,Bool.false_and,Bool.xor_false]
  rfl

theorem track (n : Nat) : Track (line true) 200 n := by
  intro k le i hi
  have h := (((installed commands 2).1.noKick.right k).1)
  rw [Nat.zero_add] at h
  change Compass.Lane .right (frame (Compass.full false (line true)) (10*k))
    (10*k) (399-9*↑k) at h
  rw [unaltered] at h
  have a := h.early (180+↑i-9*↑k) (by omega)
  rw [frame,show (180:Int)+↑i-9*↑k+↑(10*k:Nat)=200+↑k-20+↑i by omega] at a
  rw [a,stock ⟨i,hi⟩,Compass.stock]
  exact Compass.bit.same (by dsimp;omega)

theorem plain_lead : Lead (line true) (line false) 200 := by
  have p := source.input commands
  refine ⟨fun i lo => p.2.2 _ (by omega),p.1,?_⟩
  rw [show line false (200+1)=source commands 1 201 by rfl,p.2.2 _ (by decide)]
  exact ((track 0 0 (by decide)) 21 (by decide)).symm

theorem forever (b : Bool) (k : Nat) :
    let z := run (line b) (10*k)
    visit z (200+↑k) b ∧ z (200+↑k)=b ∧ run z 10 (200+↑k+1)=b := by
  have g := track k k (by omega)
  cases b
  · have e := plain_lead.follows (track k)
    exact ⟨e.visit g,e.2.1,(e.next g).2.1⟩
  have r := g.out 11 (by decide)
  rw [show (200:Int)+↑k-10+↑(11:Nat)=200+↑k+1 by omega] at r
  exact ⟨g.visit,g.high,r.symm⟩

theorem finite (q : Nat) : Track (launch q true) (input q) (length q) := by
  intro k le i hi
  let r := input q+↑k-20+↑i-↑(10*k:Nat)
  have high : ray (rounds q) (wait q)<r := by
    unfold r input start
    unfold length at le
    omega
  have a := preserved commands (rounds q) 1 (wait q) 2 (10*k) r high
  rw [frame,frame,show r+↑(10*k:Nat)=input q+↑k-20+↑i by unfold r;omega,
    show r-start (rounds q) 1 (wait q)+↑(10*k:Nat)=200+↑k-20+↑i by
      unfold r input;omega] at a
  exact (track k k (by omega) i hi).trans a.symm

theorem finite_lead (q : Nat) : Lead (launch q true) (launch q false) (input q) := by
  have p := one_cell q
  have v := finite q 0 (by omega) 21 (by decide)
  rw [show input q+↑(0:Nat)-20+↑(21:Nat)=input q+1 by omega] at v
  exact ⟨fun i lo => p.2.2 _ (by omega),p.1,(p.2.2 _ (by omega)).trans v.symm⟩

theorem endpoint (q : Nat) :
    10*length q=writeTime q ∧ input q+↑(length q)=Grow.read q := by
  rw [slot]
  unfold length writeTime
  omega

theorem every (q : Nat) (b : Bool) (k : Nat) (le : k≤length q) :
    let z := run (launch q b) (10*k)
    visit z (input q+↑k) b ∧ z (input q+↑k)=b := by
  have g := finite q k le
  cases b
  · have e := (finite_lead q).follows (n:=k) (fun i hi => finite q _ (by omega))
    exact ⟨e.visit g,e.2.1⟩
  exact ⟨g.visit,g.high⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
