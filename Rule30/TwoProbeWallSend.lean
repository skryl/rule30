import Rule30.TwoProbeWallReturn

/-! Transfer in the other direction and initial loading. -/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

variable {Q : Type} (p : Q → Instr Q) (q : Q) (d : Rate)

def leg (q : Q) (d : Rate) (l y : Nat) : View Q := ⟨.down q d,↑(l*d.take),y⟩

theorem downOne (l y : Nat) : next p (leg q d (l+1) y) =
    some (leg q d l (y+d.give)) := by
  have a := d.positive.1
  have ne : (((l+1)*d.take : Nat) : Int) ≠ 0 := by rw [Nat.succ_mul]; omega
  simp only [next,leg,test,ne,decide_false,table,Bool.false_eq_true,if_false,launch,
    Option.map,move]
  rw [Nat.succ_mul l d.take]
  congr 2 <;> omega

theorem send (l y : Nat) :
    Path (next p) (leg q d (l+1) y) (home q d (y+(l+1)*d.give)) := by
  induction l generalizing y with
  | zero =>
    simpa only [leg,home,Nat.zero_mul,Nat.zero_add,Nat.one_mul,Int.natCast_zero] using
      Path.single (downOne p q d 0 y)
  | succ l ih =>
    refine .append (.single (downOne p q d (l+1) y)) ?_
    rw [Nat.succ_mul (l+1),show y+((l+1)*d.give+d.give)=y+d.give+(l+1)*d.give by omega]
    exact ih (y+d.give)

theorem launchOne {u : Q} {n l : Nat}
    (h : branch (p u) (residue n) = some (q,d)) (e : 2*n=(l+1)*d.take) :
    next p (turn u n)=some (leg q d l d.give) := by
  rw [Nat.succ_mul l d.take] at e
  simp only [next,turn,test,decide_true,table,if_true,h,Option.map,launch,move,leg]
  congr 2 <;> omega

theorem arrive {u : Q} {n l : Nat}
    (h : branch (p u) (residue n) = some (q,d)) (e : 2*n=l*d.take) (pos : 0<l) :
    Path (next p) (turn u n) (home q d (l*d.give)) := by
  cases l with
  | zero => omega
  | succ l =>
    have a := launchOne p q d h e
    cases l with
    | zero =>
      simpa only [leg,home,Nat.zero_mul,Nat.zero_add,Nat.one_mul,Int.natCast_zero] using
        Path.single a
    | succ j =>
      refine .append (.single a) ?_
      rw [Nat.succ_mul (j+1),Nat.add_comm _ d.give]
      exact send p q d j d.give

theorem load {n : Nat} (h : 0<n) :
    Path (next p) (view n (origin q)) (turn q (5*n)) := by
  refine .append (b:=home q .boot (5*n)) ?_ (back p q .boot (by omega))
  cases n with
  | zero => omega
  | succ n =>
    have e := send p q .boot n (n+1)
    rw [show n+1+(n+1)*Rate.boot.give=5*(n+1) by simp only [Rate.give]; omega] at e
    simpa [leg,view,origin,gap,Rate.take] using e

end Rule30.Two.ProbeWall
