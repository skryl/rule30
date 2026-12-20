import Rule30.GridRevisitVisitThreeGate

/-!
A compact independent loader. Its 38-ray field contains three unencoded register bits. The background to the east is fixed, eventually period 20, and every site west of the field is free.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Three
open Ruler (frame)

def feedAt (m : Nat) := frame (launch 0) (start m)
def deck (k : Nat) : Row := fun z =>
  if 0<z then feedAt 0 z else (word k).testBit (-z).toNat

structure Ready (x : Row) (m k : Nat) : Prop where
  east : ∀z : Int,0<z → x z=feedAt m z
  field : ∀r : Nat,r<38 → x (-↑r)=(word k).testBit r

variable {x : Row} {m k u : Nat}

theorem loaded (k : Nat) : Ready (deck k) 0 k := by
  refine ⟨fun _ p => if_pos p,?_⟩
  intro r _
  rw [deck,if_neg (by omega),Int.neg_neg];simp

theorem blank (k : Nat) (z : Int) (l : z< -37) : deck k z=false := by
  have e : ∀v : Fin 8, word v<2^38 := by decide +kernel
  rw [deck,if_neg (by omega),←modWord]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (e ⟨k%8,by omega⟩)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem periodic (k : Nat) (z : Int) (l : 292<z) : deck k (z+20)=deck k z := by
  rw [deck,deck,if_pos (by omega),if_pos (by omega),feedAt]
  have e (t : Nat) (p : Int) (w : 292+↑t<p) :
      run (launch 0) t (p+20)=run (launch 0) t p := by
    induction t generalizing p with
    | zero => exact Dispatch.periodic _ _ (by omega)
    | succ t ih =>
      rw [run,step,step,show p+20-1=p-1+20 by omega,show p+20+1=p+1+20 by omega,
        ih (p-1) (by omega),ih p (by omega),ih (p+1) (by omega)]
  rw [Ruler.frame, Ruler.frame, show z+20+↑(start 0)=z+↑(start 0)+20 by omega]
  exact e _ _ (by omega)

private theorem common (w : List Bool) (s y : Tape) (r : Nat) (l : r<width w) :
    prefixTape w s r=prefixTape w y r := by
  induction w generalizing r with
  | nil => simp [Field.width] at l
  | cons b w ih =>
    rw [Field.width] at l
    rw [prefixTape,prefixTape,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem eastEq (u t : Nat) (z : Int) (p : 0<z) :
    frame (launch u) t z=frame (launch 0) t z := by
  apply Ruler.same (a:=1) _ t z (by omega)
  intro i e
  rw [launch,launch,Dispatch.stock,Dispatch.stock]
  split
  · rfl
  apply common
  change (292-i).toNat<292
  omega

theorem fitsAt (h : Ready x m k) (e : (u+m)%8=k%8) :
    ∀z : Int,-37≤z → x z=frame (launch u) (start m) z := by
  intro z l
  by_cases p : 0<z
  · rw [h.east z p,eastEq u _ z p]
    rfl
  let r := (-z).toNat
  have q : r<38 := by unfold r;omega
  have g := atStart u m r q
  rw [Dispatch.strip,show ↑(start m)-↑r=z+(↑(start m):Int) by unfold r;omega,
    ←modWord,e,modWord] at g
  rw [←show -(↑r:Int)=z by unfold r;omega,h.field r q,
    show -(↑r:Int)=z by unfold r;omega]
  exact g.symm

theorem fitsAny (h : Ready x m k) :
    ∀z : Int,-37≤z → x z=frame (launch (k+7*m)) (start m) z :=
  fitsAt h (by omega)

theorem Ready.advance (h : Ready x m k) : Ready (frame x 98304) (m+1) (k+1) := by
  have f := Ruler.same (fitsAny h) 98304
  rw [←Ruler.add,show start m+98304=start (m+1) by unfold start;omega] at f
  constructor
  · intro z l
    exact (f _ (by omega)).trans (eastEq _ _ z l)
  intro r l
  rw [f _ (by omega),Ruler.frame,show -↑r+↑(start (m+1))=(↑(start (m+1)):Int)-↑r by omega]
  have q := atStart (k+7*m) (m+1) r l
  rw [←modWord,show (k+7*m+(m+1))%8=(k+1)%8 by omega,modWord] at q
  exact q

end Three

end Rule30.Grid.Revisit.Visit
