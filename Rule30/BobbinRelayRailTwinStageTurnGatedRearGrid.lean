import Rule30.BobbinRelayRailTwinStageTurnGatedRearCounter
import Rule30.BobbinRelayRailTwinStageTurnRun

/-!
An affine two-operand encoding with one inverse phase for the entire
square. An unbounded family of independently chosen values controls
conditional arithmetic with a common gate, stock and observation line.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

theorem tailPeriod {x : Tape} {n i j m l : Nat} {a : Bool} {f : Program}
    (p : Loaded x n i j a (stock f 0)) (same : ∀r,f (m+l+r)=f (m+r)) (r : Nat) :
    config x n (-↑(1958*(m+l)+r : Nat))=config x n (-↑(1958*m+r : Nat)) := by
  have t : stock f (m+l)=stock f m := by
    funext k
    rw [stock,stock,same]
  rw [p.common,p.common,western,western,t]

theorem conditionalPeriod {x : Tape} {n i j : Nat} {a hold : Bool}
    (p : Loaded x n i j a (stock (conditional hold) 0)) (r : Nat) :
    config x n (-↑(3916+r : Nat))=config x n (-↑(1958+r : Nat)) := by
  apply tailPeriod p (m:=1) (l:=1)
  intro k
  rw [show 1+1+k=(1+k)+1 by omega,show 1+k=k+1 by omega,conditional,conditional]

namespace Grid

def pre (N i j : Nat) := 15*i+40*(N-j)
def post (N i j : Nat) := 11*(N-i)+33*j
def depth (N : Nat) := 1210*N+10
def count (N i : Nat) := 8250*N+220*i+67
def width (N i j : Nat) := last (pre N i j) (post N i j)+1
def reference (N i j : Nat) := steps
  (Turn.initial true false (pre N i j)
    (Turn.supply (post N i j) (Rec.concat stem.testBit 91 (fun _ => false)))) 13
def tape (N i j : Nat) (f : Program) :=
  prepare (reference N i j) (width N i j) (depth N) (stock f 0)
def initial (N i j : Nat) (f : Program) := config (tape N i j f) (width N i j)

variable {N i j k : Nat}

theorem square (u : i≤N) (v : j≤N) (f : Program) :
    Loaded (tape N i j f) (width N i j) (count N i) (110*j) true (stock f 0) := by
  have a : Turn.front true (pre N i j) (post N i j)+depth N=count N i := by
    simp [Turn.front,Turn.speed,pre,post,depth,count]
    omega
  have b : Turn.back false (pre N i j) (post N i j)=depth N+110*j := by
    simp [Turn.back,Stage.rate,pre,post,depth]
    omega
  obtain ⟨h,d⟩ := Turn.execute true false (pre N i j) (post N i j)
    (Rec.concat stem.testBit 91 (fun _ => false))
  unfold Result at h
  have p := prepared (by unfold last;omega) h (r:=depth N) (by rw [b];omega)
    (Stage.unpack d).1 (stock f 0)
  rw [a,b,Nat.add_sub_cancel_left] at p
  exact p

theorem contact (u : i≤N) (v : j≤N) (f : Program) :
    let x := initial N i j f
    x 377=(j != 0) ∧ Rule30.run x 1 377=(j != 0) ∧ Rule30.run x 1 376=(j==0) := by
  have e := (square u v f).pinsAt
  cases j
  · exact e
  simpa [initial] using e

theorem directionTest (u : i≤N) (v : j≤N) :
    let x := initial N i j direction
    ((∀r<k,test x r=true) ∧ test x k=false) ↔ j≠0 ∧ k=count N i := by
  have h := (square u v direction).switch (k:=k)
  simpa only [initial,show (110*j≠0) ↔ j≠0 by omega] using h

theorem keep (u : i≤N) (v : j≤N) (k : Nat) :
    test (initial N i j (conditional true)) k=true ∧
    Seen (tape N i j (conditional true)) (354+1365*(k+1))
      (width N i j+467+1958*(k+1)) ⟨count N i-cost j,true⟩ := by
  have q : cost (110*j)=cost j := by cases j <;> simp [cost] <;> omega
  have h := (square u v (conditional true)).retain (by rw [q];cases j <;> simp [cost,count]) k
  rw [q] at h
  exact h

theorem spend (u : i≤N) (v : j≤N) :
    let x := initial N i j (conditional false)
    ((∀r<k,test x r=true) ∧ test x k=false) ↔ k+cost j=count N i+1 := by
  have h := (square u v (conditional false)).countDown (k:=k)
  rw [show cost (110*j)=cost j by cases j <;> simp [cost] <;> omega] at h
  exact h

end Grid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
