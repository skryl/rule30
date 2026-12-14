import Rule30.CompassCargo
import Rule30.CompassToffoli

/-!
The remote input may now be any earlier result. The 18 cells on its
left select positive or negative control. Nothing on its right is used
to prepare the gate, and there is no assumption about that region.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon.Cargo
open Ruler

def base (k : Nat) : Int := -7-9*k
def travel (k : Nat) := 37+10*k

variable {x : Row} {k r : Nat} {a b : Bool}

private theorem near (h : x 50=(a ^^ true)) (k : Nat) (large : 1≤k) :
    Lane .right (frame (send a x) (travel k)) (travel k) (base k-1) ∧
    Clean (send a x) 0 (travel k) (base k+1) := by
  have e := launch h
  change Lane .right (frame (send a x) 37) 37 (-8) ∧ Clean (send a x) 0 37 (-8) at e
  have p := (e.1.right k).1
  rw [← add,show (-8:Int)-9*k=base k-1 by unfold base;omega] at p
  have q : Clean (send a x) 0 (travel k) (base k+1) := by
    have l (u : Nat) (hu : u<37) (i : Int) (hi : i<base k+1+2) :
        frame (send a x) u i=stock (0+u) i := by
      exact e.2 u hu i (by unfold base at hi;omega)
    have m : Clean (send a x) 0 37 (base k+1) := l
    have g := Port.Wake.Write.advance e.1 k
    rw [show (-8:Int)-9*k+2=base k+1 by unfold base;omega] at g
    exact m.join g (Int.le_refl _)
  exact ⟨p,q⟩

private theorem far (h : x 50=(a ^^ false)) (k : Nat) :
    Clean (send a x) 0 (26+10*(k+2)) (base k+1) := by
  have e := launch h
  change Lane .right (frame (send a x) 26) 26 12 ∧ Clean (send a x) 0 26 12 at e
  have p := e.2.join (e.1.right (k+2)).2 (by omega)
  rw [show (12:Int)-9*↑(k+2:Nat)=base k+1 by unfold base;omega] at p
  exact p

private theorem samePhase (sync : (travel k+1)%101=0) (t : Nat) (j : Int) :
    stock t (j+base k)=bed t j := by
  unfold travel at sync
  unfold base
  apply bit.same
  omega

theorem signal (h : x 50=(a ^^ b)) (sync : (travel k+1)%101=0)
    (large : 1≤k) :
    Signal (shift (send a x) (base k)) (travel k) b := by
  have clear (t : Nat) (lt : t<travel k) (j : Int) (lo : 1≤j) (hi : j≤2) :
      frame (shift (send a x) (base k)) t j=bed t j := by
    rw [move,shift,←samePhase sync]
    cases b
    · simpa only [Nat.zero_add] using
        far h k t (by unfold travel at lt;omega) (j+base k) (by omega)
    simpa only [Nat.zero_add] using
      (near h k large).2 t lt (j+base k) (by omega)
  cases b
  · have rest (j : Int) (hi : j≤2) :
        frame (shift (send a x) (base k)) (travel k) j=bed (travel k) j := by
      rw [move,shift,←samePhase sync]
      simpa only [Nat.zero_add] using
        far h k (travel k) (by unfold travel;omega) (j+base k) (by omega)
    have hi : frame (shift (send a x) (base k)) (travel k) 2=true := by
      rw [rest _ (by decide),bed,bit.same (j:=93) (by omega)]
      decide
    refine ⟨clear,?_,hi,by rw [hi,Bool.true_or]⟩
    rw [rest _ (by decide),bed,bit.same (j:=92) (by omega)]
    decide
  have p (i : Nat) (lt : i<5) :
      frame (shift (send a x) (base k)) (travel k) (↑i-1)=(17:Nat).testBit i := by
    rw [move,shift,show (↑i:Int)-1+base k=base k-1+i by omega]
    exact (near h k large).1.2.1.1 i lt
  refine ⟨clear,p 2 (by decide),p 3 (by decide),?_⟩
  have f := p 4 (by decide)
  change frame (shift (send a x) (base k)) (travel k) 3=true at f
  rw [f,Bool.or_true]

def duration (r : Nat) := 101*2^(4*r+2+1)
def count (r : Nat) := (duration r-38)/10
def span (r : Nat) := 57+9*count r

theorem duration.succ (r : Nat) : duration (r+1)=duration r*16 := by
  rw [duration,show 4*(r+1)+2+1=4*r+2+1+4 by omega,Nat.pow_add,← Nat.mul_assoc]
  rfl

theorem duration.eq (r : Nat) : duration r=travel (count r)+1 ∧ 77≤count r := by
  have e : duration r%10=8 ∧ 808≤duration r := by
    induction r with
    | zero => decide
    | succ r ih => rw [succ];omega
  unfold count travel
  omega

theorem span.eq (r : Nat) : (span r:Int)=50-base (count r) := by
  unfold span base
  omega

theorem span.wide (r : Nat) : 750≤span r := by
  have h := (duration.eq r).2
  unfold span
  omega

def Wired (x : Row) (a : Bool) (r : Nat) :=
  ∀ j : Int, 2≤j → j<span r → x j=patch a (j+base (count r))

/-- The unrestricted region starts immediately after the remote bit. -/
theorem Wired.fire (h : Wired x a r) :
    Outcome x (duration r) (4*r+2) (a ^^ x (span r)) := by
  obtain ⟨dy,large⟩ := duration.eq r
  have sync : duration r%101=0 := by unfold duration;omega
  let k := count r
  let y := shift x (-(base k))
  have c : y 50=(a ^^ (a ^^ x (span r))) := by
    unfold y k
    rw [shift,Int.add_neg_eq_sub,← span.eq]
    cases a <;> simp
  have w := signal (k:=count r) c (by omega) (by omega)
  rw [dy]
  refine w.fire ?_ (by unfold travel;omega) (m:=1) ?_
  · intro j hj
    have e := span.eq r
    rw [shift,send]
    split
    · exact h j hj (by omega)
    unfold y k
    rw [shift,show j+base (count r)+ -base (count r)=j by omega]
  rw [← dy,Nat.mul_one]
  rfl

example : duration 0=808 ∧ span 0=750 ∧ duration 1=12928 ∧ span 1=11658 := by decide

end Rule30.Rotor.Front.Pair.Compass.Ribbon.Cargo
