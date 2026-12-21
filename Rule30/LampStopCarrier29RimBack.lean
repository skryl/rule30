import Rule30.LampStopCarrier29RimBoard

/-! A shared 010 block forces equality of the predecessor bits to its west.
This lemma makes the receiver usable even after a long program with unknown intermediate histories. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Back

def lock (x : Row) (j : Int) := x j=false ∧ x (j-1)=true ∧ x (j-2)=false

variable {x y : Row} {j : Int} {n p k : Nat}

theorem backStep (x : Row) (j : Int) :
    x j=(frame x 1 j ^^ (x (j+1) || x (j+2))) := by
  rw [Three.drift x 0,Ruler.origin]
  cases x j <;> cases x (j+1) <;> cases x (j+2) <;> rfl

private theorem three : ∀a b c d e : Bool,
    (c ^^ (b || a))=false → (d ^^ (c || b))=true → (e ^^ (d || c))=false → e=true :=
  by decide

theorem force (h : lock (frame x 1) j) : x (j-2)=true := by
  unfold lock at h
  obtain ⟨a,b,c⟩ := h
  rw [Three.drift x 0,Ruler.origin] at a b c
  rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at b
  rw [show j-2+1=j-1 by omega,show j-2+2=j by omega] at c
  exact three _ _ _ _ _ a b c

theorem reverse (a : ∀i≤j,frame x 1 i=frame y 1 i) (l : lock (frame y 1) j) :
    ∀i≤j-2,x i=y i := by
  have m : lock (frame x 1) j := by
    rw [lock,a _ (by omega),a _ (by omega),a _ (by omega)]
    exact l
  have f (d : Nat) : x (j-2-d)=y (j-2-d) ∧ x (j-3-d)=y (j-3-d) := by
    induction d with
    | zero =>
      rw [show j-2-↑(0:Nat)=j-2 by omega,show j-3-↑(0:Nat)=j-3 by omega]
      refine ⟨(force m).trans (force l).symm,?_⟩
      rw [backStep x,backStep y,show j-3+1=j-2 by omega,force m,force l,
        a _ (by omega),Bool.true_or,Bool.true_or]
    | succ d ih =>
      rw [show j-2-↑(d+1:Nat)=j-3-↑d by omega]
      refine ⟨ih.2,?_⟩
      rw [backStep x,backStep y,a _ (by omega),
          show j-3-↑(d+1:Nat)+1=j-3-↑d by omega,
          show j-3-↑(d+1:Nat)+2=j-2-↑d by omega,ih.1,ih.2]
  intro i e
  have f := (f (j-2-i).toNat).1
  rw [show j-2-↑(j-2-i).toNat=i by omega] at f
  exact f

def nominal (n p : Nat) : Row := fun i =>
  if i≤ -↑n then field p (-i-↑n).toNat
  else if i=1-↑n then decide (mode p=hot) else decide (mode p=warm)

theorem standard (n p : Nat) : Stock (nominal n p) n p := by
  intro k i l
  change i<293 at l
  rw [nominal,if_pos (by omega),field]
  have m : ((- -↑(n+293*k+i:Nat):Int)-↑n).toNat=293*k+i := by omega
  rw [m,show (293*k+i)/293=k by omega,show (293*k+i)%293=i by omega]

theorem head (n p : Nat) : trit (nominal n p) n 0=mode p := by
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,nominal,nominal,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_pos rfl]
  cases mode p <;> rfl

theorem roll (n p : Nat) : Stock (frame (nominal n p) 1) n (p+1) := by
  apply (standard n p).until
  intro i l
  rw [show i=0 by omega,Nat.add_zero]
  exact head n p

def Clean (x : Row) (n p k : Nat) := ∀i≥k,x (-↑(n+i:Nat))=field p i

theorem clean (s : Stock x n p) : Clean x n p 0 := by
  intro i _
  have h := s.same (standard n p) rfl (-↑(n+i:Nat)) (by omega)
  rw [nominal,if_pos (by omega),show ((- -↑(n+i:Nat):Int)-↑n).toNat=i by omega] at h
  exact h

theorem restore {u : Nat} (h : Clean (frame x 1) n p k) (l : k≤u)
    (m : field p u=false ∧ field p (u+1)=true ∧ field p (u+2)=false) {v : Nat}
    (e : (v+1)%58=p%58) : Clean x n v (u+3) := by
  have t (i : Nat) : frame (nominal n v) 1 (-↑(n+i:Nat))=field p i := by
    rw [clean (roll n v) i (by omega),field,field,Plate.word,Plate.word,
        show (v+1+9*(i/293))%58=(p+9*(i/293))%58 by omega]
  have f : ∀i≤ -↑(n+u:Nat),frame x 1 i=frame (nominal n v) 1 i := by
    intro i a
    let q := (-i-↑n).toNat
    rw [show i= -↑(n+q:Nat) by unfold q;omega,h q (by unfold q;omega),t]
  have g : lock (frame (nominal n v) 1) (-↑(n+u:Nat)) := by
    rw [lock,show (-↑(n+u:Nat)-1:Int)= -↑(n+(u+1):Nat) by omega,
      show (-↑(n+u:Nat)-2:Int)= -↑(n+(u+2):Nat) by omega,t,t,t]
    exact m
  intro i a
  rw [reverse f g _ (by omega)]
  exact clean (standard n v) i (by omega)

end Back
end Rule30.LampStop.Carrier29.Rim
