import Rule30.GridRevisitVisitThreeWind

/-!
A complete eastern period synchronizes the inverse Rule 30 recurrence.
When the observed output agrees with the reference through a period,
two adjacent predecessor bits are forced. Every earlier site can then
be reconstructed toward the west. Only the reference row needs to
have the specified eastern exterior.
-/
namespace Rule30.Grid.Revisit.Visit.Three.SyncWest
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

def pair (x : Row) (z : Int) := (x z,x (z+1))

def advance (x : Row) : Row := fun z => x z ^^ (x (z+1) || x (z+2))

def back (b : Bool) (p : Bool × Bool) := (b ^^ (p.1 || p.2),p.1)

def recover (w : Nat → Bool) : Nat → Bool × Bool → Bool × Bool
  | 0,p => p
  | n+1,p => recover w n (back (w n) p)

/-- No predecessor bits have to be supplied to the right of the
    twenty observed cells. Each of the twelve wind phases works. -/
theorem synchronizes (k : Nat) (p : Bool × Bool) :
    recover (phaseBit k) 20 p=recover (phaseBit k) 20 (false,false) := by
  have e : ∀t : Fin 12,∀a b : Bool,
      recover (phaseBit t) 20 (a,b)=recover (phaseBit t) 20 (false,false) := by
    decide +kernel
  have q : phaseBit (k%12)=phaseBit k := by funext j;simp [phaseBit]
  simpa only [q] using e ⟨k%12,by omega⟩ p.1 p.2

private theorem one (x : Row) (z : Int) :
    back (advance x z) (pair x (z+1))=pair x z := by
  simp [back,advance,pair,show z+1+1=z+2 by omega,Bool.xor_assoc]

theorem reconstruct (x : Row) (z : Int) (w : Nat → Bool) (n : Nat)
    (h : ∀j : Nat,j<n → advance x (z+↑j)=w j) :
    recover w n (pair x (z+↑n))=pair x z := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    rw [recover,←h n (by omega),show z+↑(n+1:Nat)=z+↑n+1 by omega,one]
    exact ih fun j l => h j (by omega)

def Through (a : Int) (x y : Row) := ∀z : Int,z≤a → x z=y z

private theorem westward {x y : Row} {a : Int}
    (h : Through a (advance x) (advance y))
    (p : pair x (a+1)=pair y (a+1)) : Through a x y := by
  have e (n : Nat) : pair x (a+1-↑n)=pair y (a+1-↑n) := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      let z := a+1-↑(n+1:Nat)
      rw [← one x z,← one y z,h z (by unfold z;omega),
        show z+1=a+1-↑n by unfold z;omega,ih]
  intro z l
  have q := e (a+1-z).toNat
  rw [show a+1-↑(a+1-z).toNat=z by omega] at q
  exact congrArg Prod.fst q

/-- Trace back through one Rule 30 tick, losing twenty cells at
    the right end of the observation. -/
theorem pull {x y : Row} {k : Nat} (d : Nat) (e : East (advance x) k)
    (h : Through (20*↑(d+1:Nat)) (advance x) (advance y)) :
    Through (20*↑d) x y := by
  let z : Int := 20*↑d+1
  have a (j : Nat) (l : j<20) : advance x (z+↑j)=phaseBit k j := by
    rw [e _ (by unfold z;omega),wind,phaseBit,phaseBit,
      show (z+↑j-1).toNat%20=j%20 by unfold z;omega]
  have b (j : Nat) (l : j<20) : advance y (z+↑j)=phaseBit k j :=
    (h _ (by unfold z;omega)).symm.trans (a j l)
  apply westward (fun i l => h i (by omega))
  rw [←reconstruct x z _ 20 a,←reconstruct y z _ 20 b,synchronizes _ (pair x _),synchronizes _ (pair y _)]

/-- West-moving coordinates. The initial west edge stays at its
    original index in this frame. -/
def west (x : Row) (t : Nat) : Row := fun j => frame x t (j-2*↑t)

theorem absolute (x : Row) (t : Nat) (j : Int) :
    west x t j=Rule30.run x t (j-↑t) := by
  rw [west,Ruler.frame,show j-2*↑t+↑t=j-↑t by omega]

theorem rollback {x y : Row} {k : Nat} (e : East x k) (t s : Nat)
    (h : Through (22*↑(t+1:Nat)) (west x (t+1)) (west y (s+1))) :
    Through (22*↑t) (west x t) (west y s) := by
  let v : Row := fun z => frame y s (z+2*↑t-2*↑s)
  have q : advance (frame x t)=frame x (t+1) :=
    funext fun z => (drift x t z).symm
  have u : Through (20*↑(t+1:Nat)) (advance (frame x t)) (advance v) := by
    intro z l
    have c := h (z+2*↑(t+1:Nat)) (by omega)
    rw [west,west,Int.add_sub_cancel,show z+2*↑(t+1:Nat)-2*↑(s+1:Nat)=z+2*↑t-2*↑s by omega,
      drift y] at c
    rw [q,c,advance]
    dsimp only [v]
    rw [show z+1+2*↑t-2*↑s=z+2*↑t-2*↑s+1 by omega,
      show z+2+2*↑t-2*↑s=z+2*↑t-2*↑s+2 by omega]
  have r := pull t (k:=k+(t+1)) (by rw [q];exact e.stays _) u
  intro j l
  have c := r (j-2*↑t) (by omega)
  dsimp only [v] at c
  rw [Int.sub_add_cancel] at c
  exact c

end Rule30.Grid.Revisit.Visit.Three.SyncWest
