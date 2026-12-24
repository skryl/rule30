import Rule30.TwoProbeWallNumber
import Rule30.TwoProbeWallSend

/-! Each nonhalting instruction is one positive round trip. -/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

variable {Q : Type} (p : Q → Instr Q)

def value (t : Nat) (s : Config Q) := code t s.x s.y
def base (t : Nat) (s : Config Q) : View Q := turn s.pc (value t s)

theorem rates (t : Nat) (s : Config Q) (h : ¬stopped p s) :
    ∃ d l, branch (p s.pc) (residue (value t s))=some ((step p s).pc,d) ∧
      2*value t s=l*d.take ∧ 0<l ∧ l*d.give=value (t+1) (step p s) := by
  rcases s with ⟨q,x,y⟩
  simp only [stopped] at h
  simp only [step,value]
  have a := positive t x y
  cases e : p q with
  | halt => contradiction
  | incX q' =>
    refine ⟨.raiseX,code t x y,rfl,by simp [Rate.take,Nat.mul_comm],a,?_⟩
    simp only [Rate.give,aged,raisedX]
    omega
  | incY q' =>
    refine ⟨.raiseY,code t x y,rfl,by simp [Rate.take,Nat.mul_comm],a,?_⟩
    simp only [Rate.give,aged,raisedY]
    omega
  | decX n z =>
    cases x with
    | zero =>
      refine ⟨.keep,code t 0 y,?_,by simp [Rate.take,Nat.mul_comm],a,?_⟩
      · simp [branch,testX]
      · simp [Rate.give,aged,Nat.mul_comm]
    | succ x =>
      refine ⟨.lowerX,code t x y,?_,?_,positive t x y,?_⟩
      · simp [branch,testX]
      · simp only [Rate.take,raisedX];omega
      · simp [Rate.give,aged,Nat.mul_comm]
  | decY n z =>
    cases y with
    | zero =>
      refine ⟨.keep,code t x 0,?_,by simp [Rate.take,Nat.mul_comm],a,?_⟩
      · simp [branch,testY]
      · simp [Rate.give,aged,Nat.mul_comm]
    | succ y =>
      refine ⟨.lowerY,code t x y,?_,?_,positive t x y,?_⟩
      · simp [branch,testY]
      · simp only [Rate.take,raisedY];omega
      · simp [Rate.give,aged,Nat.mul_comm]

theorem moveSource (t : Nat) (s : Config Q) (h : ¬stopped p s) :
    Path (next p) (base t s) (base (t+1) (step p s)) := by
  obtain ⟨d,l,b,e,a,g⟩ := rates p t s h
  have c := arrive p (step p s).pc d b e a
  rw [g] at c
  exact .append c (back p _ _ (positive ..))

theorem halted (t : Nat) (s : Config Q) (h : stopped p s) :
    next p (base t s)=none := by
  unfold stopped at h
  simp [next,base,turn,test,table,h,branch]

end Rule30.Two.ProbeWall
