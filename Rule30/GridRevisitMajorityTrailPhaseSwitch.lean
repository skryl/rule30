import Rule30.GridRevisitMajorityTrailPhaseBlank

/-!
A fresh cell under a full phase cannot keep its outgoing OR high forever. If it did, the two mirror copies of the live contact would force a toggle on every tick and also an extra toggle after an even number of ticks.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase
variable {x y : Tape} {k i t : Nat}

def aligned (x : Tape) (k : Nat) := ∀i≤pin k,x i=spike i

theorem aligned.live (h : aligned x k) (t : Nat) (i : Nat) (l : i≤pin k) :
    steps x t i=steps spike t i :=
  Machine.Fixed.tickSame (n:=pin k+1) (fun j u=>h j (by omega)) t i (by omega)

def present (x : Tape) (k t : Nat) := steps x t (pin k+1) || steps x t (pin k)
def witness (x : Tape) (k t : Nat) :=
  (steps x t (pin k+1) ^^ steps x (t+2^k) (pin k+1)) ^^ steps x t (pin k)

theorem carrier (x : Tape) (t : Nat) (i : Nat) (l : 0<i) :
    steps x (t+1) (i+1)=(steps x t (i+1) ^^ (steps x t i || steps x t (i-1))) := by
  cases i with
  | zero => omega
  | succ i => rw [steps,push];simp

theorem low (l : 0<k) (p : ∀j,present x k j=true)
    (h : steps x t (pin k)=false) (v : steps x t (pin k-1)=false) :
    steps x (t+1) (pin k)=false := by
  have w := lower k l
  have a : steps x t (pin k+1)=true := by simpa [present,h] using p t
  have b : steps x (t+1) (pin k+1)=true := by rw [carrier _ _ _ (by omega),a,h,v]; rfl
  cases y : steps x (t+1) (pin k)
  · rfl
  have r : steps x (t+1) (pin k-1)=true := by
    obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le (show 2≤pin k from w)
    rw [Nat.add_comm] at g
    rw [g] at v h y ⊢
    rw [show i+2-1=i+1 by omega] at v ⊢
    rw [steps,push,h,v] at y
    have z : steps x t i=true := by simpa using y
    cases i with
    | zero => rw [steps,push,v,z];rfl
    | succ i => rw [steps,push,v,z];rfl
  have c := p (t+1+1)
  have q:=carrier x (t+1) (pin k-1) (by omega)
  rw [show pin k-1+1=pin k by omega] at q
  rw [present,carrier _ _ _ (by omega),b,y,q,y,r] at c
  contradiction

theorem force (l : 0<k) (h : aligned x k) (p : ∀j,present x k j=true)
    (t : Nat) : steps x (t+1) (pin k)=(steps x t (pin k) ^^ steps x t (pin k-1)) := by
  have w := lower k l
  cases v : steps x t (pin k-1)
  · rw [Bool.xor_false]
    cases a : steps x t (pin k)
    · exact low l p a v
    have r := low l p (t:=t+2^k) (by
      rw [h.live _ _ (by omega),flip,←h.live _ _ (by omega),a];rfl) (by
      rw [h.live _ _ (by omega),cycle k _ _ (by omega),←h.live _ _ (by omega),v])
    rw [show t+2^k+1=t+1+2^k by omega,h.live _ _ (by omega),flip,
      ←h.live _ _ (by omega)] at r
    simpa using r
  rw [show steps x (t+1) (pin k)=(steps x t (pin k) ^^ (steps x t (pin k-1) || steps x t (pin k-1-1))) by
        simpa [show pin k-1+1=pin k by omega] using carrier x t (pin k-1) (by omega),v]
  rfl

theorem alternate (l : 0<k) (h : aligned x k) (p : ∀j,present x k j=true)
    (t : Nat) : witness x k (t+1)= !witness x k t := by
  have u := positive k
  rw [witness,witness,show t+1+2^k=t+2^k+1 by omega,
    carrier _ _ _ u,carrier _ _ _ u,force l h p,
    h.live (t+2^k) (pin k) (by omega),flip,←h.live _ _ (by omega),
    h.live (t+2^k) (pin k-1) (by omega),cycle k _ _ (by omega),←h.live _ _ (by omega)]
  exact (by decide : ∀a b c d : Bool,
    (((a ^^ (c || d)) ^^ (b ^^ ((!c) || d))) ^^ (c ^^ d))= !((a ^^ b) ^^ c)) _ _ _ _

theorem available (l : 0<k) (h : aligned x k) : ∃t,present x k t=false := by
  apply Classical.byContradiction
  intro e
  have p (j : Nat) : present x k j=true := by
    cases z : present x k j
    · exact False.elim (e ⟨j,z⟩)
    rfl
  have even (m : Nat) : witness x k (m*2)=witness x k 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.succ_mul,alternate l h p,alternate l h p,Bool.not_not,ih]
  have z : witness x k (2^k)=witness x k 0 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ,even]
  have a : steps x 0 (pin k)=false := by
    have u := positive k
    rw [steps,h _ (by omega)];simp [spike,show pin k≠0 by omega]
  have b : steps x (2^k) (pin k)=true := by
    rw [h.live _ _ (by omega)]
    simpa [steps,show spike (pin k)=false from (h _ (by omega)).symm.trans a] using flip k 0
  have c : steps x (2^k+2^k) (pin k)=false := by
    rw [h.live _ _ (by omega),flip,←h.live _ _ (by omega),b];rfl
  have aa : steps x 0 (pin k+1)=true := by simpa [present,a] using p 0
  have cc : steps x (2^k+2^k) (pin k+1)=true := by simpa [present,c] using p (2^k+2^k)
  rw [witness,witness,aa,cc,a,b,Nat.zero_add] at z
  cases q : steps x (2^k) (pin k+1) <;> simp [q] at z

end Trail.Phase

end Rule30.Grid.Revisit.Majority
