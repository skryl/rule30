import Rule30.CompassTritSlab

/-!
X is 3x or 3x+2 while Y starts at two in both inputs. After
the first division the two X values agree and the old low digit
is at the high end of Y. The command there either decrements Y
or increments the now independent value x.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)
open Sweep (target)

theorem fromValue {d c x : Nat} (h : c+3=base (d+1)*(x+1)) :
    decode (d+1) c=⟨x,2⟩ := by
  have p := positive d
  have q : 2<base (d+1) := by rw [radix];omega
  have z : c=combine (d+1) ⟨x,2⟩ := by
    rw [combine]
    dsimp only
    rw [Nat.mul_succ] at h;omega
  rw [z,decodes (u:=⟨x,2⟩) q]

theorem starts (d x : Nat) :
    valid (left d x) ∧ valid (right d x) ∧
      registers (d+1) (left d x)=⟨3*x,2⟩ ∧
      registers (d+1) (right d x)=⟨3*x+2,2⟩ := by
  obtain ⟨a,b,c⟩ := suffix x
  obtain ⟨e,f,g⟩ := shifted a b
  obtain ⟨h,v⟩ := tapeValue e f d
  obtain ⟨k,w⟩ := tapeValue a b (d+1)
  refine ⟨h,k,fromValue ?_,fromValue ?_⟩
  · rw [left,v,g,c]
  rw [right,w,c,radix (d+1),Nat.mul_comm 3,Nat.mul_assoc,show 3*(x+1)=3*x+2+1 by omega]

theorem fires (d m : Nat) : target (tape d m)=0 := by
  rw [edge,tape,Nat.testBit_add_one _ 1,Nat.testBit_add_one _ 0,
    Nat.testBit_zero,Nat.testBit_zero]
  simp;omega

theorem shared {n d x t : Nat} (v : valid n) (a : registers (d+1) n=⟨3*x+t,2⟩)
    (h : target n=0) (p : t<3) :
    registers (d+1) (step n)=⟨x,base d*(2-t)⟩ ∧
      registers (d+1) (step (step n))=advance (d+1) ⟨x,base d*(2-t)⟩ := by
  have e : registers (d+1) (step n)=⟨x,base d*(2-t)⟩ := by
    rw [(counterStep v (d+1)).2,a,h,run,divide]
    simp [show (3*x+t)/3=x by omega,show (3*x+t)%3=t by omega]
  have u := Sweep.distinct n
  change _≠target (step n) at u
  rw [(counterStep (transition v).1 (d+1)).2,e,run,decide_eq_false (by omega),if_neg (by decide)]
  exact ⟨rfl,rfl⟩

theorem outcomes (d x : Nat) :
    registers (d+1) (step (left d x))=⟨x,base d*2⟩ ∧
      registers (d+1) (step (right d x))=⟨x,0⟩ ∧
      registers (d+1) (step (step (left d x)))=⟨x,base d*2-1⟩ ∧
      registers (d+1) (step (step (right d x)))=⟨x+1,base (d+1)-1⟩ := by
  obtain ⟨a,b,c,e⟩ := starts d x
  obtain ⟨l,u⟩ := shared (t:=0) a c (fires ..) (by decide)
  obtain ⟨r,v⟩ := shared (t:=2) b e (fires ..) (by decide)
  refine ⟨l,by rw [r];simp,?_,?_⟩
  · rw [u]
    have p := positive d
    simp [advance,show base d≠0 by omega];omega
  rw [v];simp [advance]

end Rule30.Rotor.Front.Pair.Compass.Trit
