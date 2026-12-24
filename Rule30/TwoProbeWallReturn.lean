import Rule30.TwoProbeWallPaths

/-! Exact transfer between the two positions. The observer never
tests or counts the number of steps in either leg. -/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

variable {Q : Type} (p : Q → Instr Q) (q : Q) (d : Rate)

def home (q : Q) (d : Rate) (n : Nat) : View Q := ⟨.down q d,0,n⟩
def turn (q : Q) (n : Nat) : View Q := ⟨.up q (residue n),2*(n : Int),0⟩

theorem afterUp (a : Nat) : residue ((residue a).val+1) = residue (a+1) := by
  apply Fin.ext
  simp only [residue]
  omega

theorem upOne (a b : Nat) : next p ⟨.up q (residue a),2*(a : Int),↑b+1⟩ =
    some ⟨.up q (residue (a+1)),2*((a+1 : Nat) : Int),b⟩ := by
  have ne : (b : Int)+1 ≠ 0 := by omega
  simp [next,test,ne,table,move,afterUp]
  omega

theorem firstUp (b : Nat) : next p (home q d (b+1)) =
    some ⟨.up q (residue 1),2*(1 : Int),b⟩ := by
  simp [next,home,test,table,move]

theorem climb (a b : Nat) :
    Path (next p) (home q d (b+a+1)) ⟨.up q (residue (a+1)),2*↑(a+1 : Nat),b⟩ := by
  induction a generalizing b with
  | zero =>
    rw [Nat.add_zero]
    exact .single (firstUp p q d b)
  | succ a ih =>
    rw [show b+(a+1)+1=b+1+a+1 by omega]
    refine .append (ih (b+1)) (.single ?_)
    rw [Int.natCast_add,Int.natCast_one]
    exact upOne p q (a+1) b

theorem back {n : Nat} (h : 0<n) : Path (next p) (home q d n) (turn q n) := by
  cases n with
  | zero => omega
  | succ n =>
    have e := climb p q d n 0
    rw [Nat.zero_add] at e
    exact e

end Rule30.Two.ProbeWall
