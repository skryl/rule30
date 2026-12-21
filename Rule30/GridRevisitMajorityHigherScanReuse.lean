import Rule30.GridRevisitMajorityHigherScan

/-!
The odd member of each generated pair drives all later odd members while the carry travels. A forced change made at any one of those generated cells changes every later odd write through the first collision.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Sweep
open Field.Crystal

variable {x : Tape} {n k a i j r t m : Nat} {b : Bool}

theorem untouched (u : 2*t≤j) (h : ∀r<j,x (n+r)=false) :
    steps x t (n+j)=x (n+j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have g : steps x t (n+(j-2))=false :=
      (ih (by omega) (fun r l => h r (by omega))).trans (h _ (by omega))
    have e : steps x t (n+(j-1))=false :=
      (ih (by omega) (fun r l => h r (by omega))).trans (h _ (by omega))
    rw [steps,show n+j=n+(j-2)+2 by omega,push,
        show n+(j-2)+2=n+j by omega,show n+(j-2)+1=n+(j-1) by omega,
        g,e,ih (by omega) h]
    simp

theorem carry (m : Nat) (h : ∀r<2*m+1,x (n+1+r)=false) :
    steps x (m+1) (n+2*(m+1))=(x (n+2*(m+1)) ^^ x n) := by
  induction m with
  | zero =>
    have y : x (n+1)=false := h 0 (by decide)
    change push x (n+2)=(_ ^^ _)
    rw [push,y];simp
  | succ m ih =>
    have e : steps x (m+1) (n+2*(m+1))=x n := by
      rw [ih (fun r l => h r (by omega)),show n+2*(m+1)=n+1+(2*m+1) by omega,h _ (by omega)]
      simp
    have g : steps x (m+1) (n+2*(m+1)+1)=false := by
      rw [show n+2*(m+1)+1=n+1+2*(m+1) by omega,untouched (t:=m+1) (j:=2*(m+1)) (by omega) (fun r l => h r (by omega)),
        h _ (by omega)]
    have f : steps x (m+1) (n+2*(m+1)+2)=x (n+2*(m+1)+2) := by
      rw [show n+2*(m+1)+2=n+1+(2*(m+1)+1) by omega]
      exact untouched (by omega) h
    rw [steps,show n+2*(m+1+1)=n+2*(m+1)+2 by omega,push,e,g,f]
    simp

def pin (n t : Nat) := n+12+2*t
def force (x : Tape) (n i t : Nat) (c : Bool) :=
  RingScan.replace (steps x (beginAt i+t)) (pin n t) c

/-- At t=0 this intervenes on the generated marker. For t>0 the pin
is the later (odd) member of the pair written at that tick. -/
theorem rewrite (hn : 2≤n) (u : live x n i b) (p : drop x n=load empty)
    (e : ∀r<2*t+2*m+1,Dial.cell source i r=false) (c : Bool) :
    steps (force x n i t c) (m+1) (pin n (t+m+1))=
      (Dial.cell source i (2*t+2*m+1) ^^ c) := by
  obtain ⟨_,_,f⟩ := seed hn u p
  have s (r : Nat) (l : r≤2*m+1) :
      force x n i t c (pin n t+1+r)=Dial.cell source i (2*t+r) := by
    rw [force,RingScan.replace,if_neg (by omega),steps_add,
      show pin n t+1+r=n+13+(2*t+r) by unfold pin;omega,
      untouched (by omega) (fun q lq => (congrFun f q).trans (e q (by omega)))]
    exact congrFun f _
  rw [show pin n (t+m+1)=pin n t+2*(m+1) by unfold pin;omega,
    carry m (fun r l => (s r (by omega)).trans (e _ (by omega))),
    show pin n t+2*(m+1)=pin n t+1+(2*m+1) by omega,
    s _ (by omega),show 2*t+(2*m+1)=2*t+2*m+1 by omega]
  simp [force,RingScan.replace]

theorem forever (hn : 2≤n) (u : live x n 0 b) (p : drop x n=load empty)
    (t m : Nat) (c : Bool) :
    steps x (beginAt 0+t) (pin n t)=(!b) ∧
    steps (force x n 0 t c) m (pin n (t+m))=c := by
  constructor
  · cases t with
    | zero => exact (seed hn u p).2.1
    | succ t =>
      have q := (zero hn u p).mpr rfl (2*t+1)
      rwa [sample,show tick (2*t+1)=t+1 by unfold tick;omega,
        show ray n (2*t+1)=pin n (t+1) by unfold pin ray;omega] at q
  · cases m with
    | zero => simp [steps,force,RingScan.replace]
    | succ m =>
      rw [←Nat.add_assoc,rewrite hn u p (fun _ _ => rfl),Dial.zero]
      simp

end Higher.Lever.Sweep

end Rule30.Grid.Revisit.Majority
