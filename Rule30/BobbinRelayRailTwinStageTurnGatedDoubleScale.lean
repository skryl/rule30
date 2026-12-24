import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleTest

/-!
A common delay recovers consecutive logical front values. Each input
square has the same timing and exterior. Both complete operands can
be read, and the second debit tests the result of the first.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def tick (B : Nat) := 313+15*B

def debitAt (y : Row) (B k : Nat) :=
  Rule30.run y (1663+15*B+1365*k) (15*(B:Int)-294-593*↑k)

variable {x : Tape} {n B i j k : Nat} {a : Bool} {f : Program}

namespace Loaded

theorem delayed (p : Loaded x n (B+i) j a (stock f 0)) :
    Pair (steps x (tick B)) (n+407) (lead (j != 0)) (marker (j != 0)) i (j+23+B) ∧
    Placed (steps x (tick B)) (n+407) (Rear.value i j) f := by
  obtain ⟨h,t⟩ := p.crossing
  rw [show B+i+19=i+(19+B) by omega] at h
  obtain ⟨u,z⟩ := delay h
  rw [show tick B=28+15*(19+B) by unfold tick;omega,steps_add,
    show j+23+B=j+4+(19+B) by omega]
  exact ⟨u,by omega,u.forward,z.restore t⟩

theorem delayedRead (p : Loaded x n (B+i) j a (stock f 0))
    (l : Legal (Rear.value i j) f k) :
    Seen x (tick B+1365*k) (n+407+1958*k) (stateAt (Rear.value i j) f k) := by
  obtain ⟨u,v⟩ := p.delayed.2.read l
  constructor
  · intro r h
    rw [Nat.add_assoc (tick B),steps_add]
    exact u r h
  rw [Nat.add_assoc (tick B),Nat.add_assoc (tick B),steps_add]
  exact v

theorem delayedDebit (p : Loaded x n (B+i) j a (stock f 0))
    (l : Legal (Rear.value i j) f k) :
    debitAt (config x n) B k=false ↔
      ¬(stateAt (Rear.value i j) f k).enabled (f k) := by
  have e := p.delayed.2.disabled l
  rw [probe,←steps_add,←run_eq] at e
  rw [debitAt,translate]
  dsimp only [atTime,Cascade.frame,tick] at e
  rw [Int.zero_add,show 313+15*B+(1365*k+1350)=1663+15*B+1365*k by omega] at e
  rw [show 15*(B:Int)-294-593*↑k-↑(n+407 : Nat)=
    (↑(1663+15*B+1365*k : Nat)-↑(n+407+1958*k+1957 : Nat) : Int) by omega]
  exact e

theorem delayedSecond (p : Loaded x n (B+i) j a (stock (Rear.conditional false) 0))
    (l : Rear.cost j≤i) :
    debitAt (config x n) B 0=true ∧
    Seen x (tick B+1365) (n+2365) ⟨i-Rear.cost j,true⟩ ∧
    (debitAt (config x n) B 1=false ↔ i-Rear.cost j=0) := by
  have h := (Rear.validConditional i j 1).mpr (by omega)
  have e := p.delayedDebit h
  have w := p.delayedRead h
  rw [show 1=0+1 by decide,Rear.modified] at w e
  refine ⟨?_,w,?_⟩
  · cases z : debitAt (config x n) B 0
    · exact ((p.delayedDebit (k:=0) (by intro r hr;omega)).mp z (h _ (by omega))).elim
    rfl
  rw [e,Value.bad]
  simp [Rear.conditional]

end Loaded

namespace Exact

def pre (i j : Nat) := 50*(i+j)
def post (N i j : Nat) := 41*(2*N-i-j)
def phase (N i j : Nat) := 2460*N+10-80*i-81*j
def bias (N : Nat) := 15498*N+67
def width (N i j : Nat) := last (pre i j) (post N i j)+1
def budget (N : Nat) := 1707+293200*N

def reference (N i j : Nat) := steps
  (Turn.initial false true (pre i j)
    (Turn.supply (post N i j) (Rec.concat stem.testBit 130 (fun _ => false)))) 13
def tape (N i j : Nat) (f : Program) :=
  prepare (reference N i j) (width N i j) (phase N i j) (stock f 0)
def initial (N i j : Nat) (f : Program) := config (tape N i j f) (width N i j)

variable {N r : Nat}

theorem preparedFor (u : i≤N) (v : j≤N) (s : Tape) :
    Loaded (prepare (reference N i j) (width N i j) (phase N i j) s)
      (width N i j) (bias N+i) j false s := by
  have e : Turn.front false (pre i j) (post N i j)+phase N i j=bias N+i := by
    simp [Turn.front,Turn.speed,pre,post,phase,bias]
    omega
  have q : Turn.back true (pre i j) (post N i j)=phase N i j+j := by
    simp [Turn.back,Stage.rate,pre,post,phase]
    omega
  obtain ⟨h,d⟩ := Turn.execute false true (pre i j) (post N i j)
    (Rec.concat stem.testBit 130 (fun _ => false))
  unfold Result at h
  have p := prepared (by unfold last;omega) h (r:=phase N i j) (by rw [q];omega)
    (Stage.unpack d).1 s
  rw [e,q,Nat.add_sub_cancel_left] at p
  exact p

theorem square (u : i≤N) (v : j≤N) (f : Program) :
    Loaded (tape N i j f) (width N i j) (bias N+i) j false (stock f 0) :=
  preparedFor u v _

theorem launch (u : i≤N) (v : j≤N) (f : Program) :
    Pair (steps (tape N i j f) (tick (bias N))) (width N i j+407)
      (lead (j != 0)) (marker (j != 0)) i (j+23+bias N) ∧
    Placed (steps (tape N i j f) (tick (bias N))) (width N i j+407) (Rear.value i j) f :=
  (square u v f).delayed

theorem shared (u : i≤N) (v : j≤N) (f : Program) :
    let y := initial N i j f
    (∀r≤i,readAt y (tick (bias N)+15*r)=(r != i)) ∧
    (∀r≤j,readAt y (rearTime (budget N) r)=(r==j)) := by
  have h := square u v f
  constructor
  · intro r l
    have w := h.readFront (r:=bias N+r) (by omega)
    rw [show tick (bias N)+15*r=Double.frontTime (bias N+r) by
      unfold tick Double.frontTime;omega]
    apply w.trans
    by_cases hr : r=i
    · simp [hr]
    exact (bne_iff_ne.mpr (show bias N+r≠bias N+i by omega)).trans (bne_iff_ne.mpr hr).symm
  intro r l
  exact h.readRear l (by unfold width last Stage.ray pre post budget;omega)

theorem operation (u : i≤N) (v : j≤N) :
    let f := Rear.conditional false
    let y := initial N i j f
    (debitAt y (bias N) 0=false ↔ i=0 ∧ j≠0) ∧
    (Rear.cost j≤i →
      Seen (tape N i j f) (tick (bias N)+1365) (width N i j+2365) ⟨i-Rear.cost j,true⟩ ∧
      (debitAt y (bias N) 1=false ↔ i-Rear.cost j=0)) := by
  have h := square u v (Rear.conditional false)
  refine ⟨?_,fun l => (h.delayedSecond l).2⟩
  have e := h.delayedDebit (k:=0) (by intro r hr;omega)
  rw [initial,e,Value.bad]
  simp [Rear.value,stateAt,Rear.conditional]

end Exact

def smallInput (a b : Bool) :=
  config (pairInput a b 1 (stock (Rear.conditional false) 0)) (limit 1)

theorem distinguish (a b : Bool) :
    Rule30.run (smallInput a b) 4963 3006=true ∧
    Rule30.run (smallInput a b) 6328 2413=(!b) := by
  have h : Loaded (pairInput a b 1 (stock (Rear.conditional false) 0)) (limit 1)
      (220+1) (if b then 1 else 0) a (stock (Rear.conditional false) 0) :=
    pairLoaded a b 1 _
  obtain ⟨u,_,v⟩ := h.delayedSecond (by cases b <;> decide)
  refine ⟨u,?_⟩
  change Rule30.run (smallInput a b) 6328 2413=false ↔ _ at v
  cases b
  · cases g : Rule30.run (smallInput a false) 6328 2413
    · exact ((by decide : ¬1-Rear.cost 0=0) (v.mp g)).elim
    rfl
  exact v.mpr (by decide)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
