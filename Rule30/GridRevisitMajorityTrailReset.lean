import Rule30.GridRevisitMajorityTrailProgram

/-!
A completed Boolean register controls an unbounded pulse count and restores the empty four-bit shift register. Both branches have the same time and width.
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

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}

def recharge : List Tile := [0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0]
private def resetRoute : Bool → List Hop
  | false => [
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨1,[(14,digits "22120121212020202120")],digits "200212200021221200212212"⟩,
    ⟨1,[],digits "20020201220021221212"⟩,
    ⟨1,[],digits "202121220002122202"⟩,
    ⟨1,[],digits "1220012200012200"⟩,
    ⟨1,[(14,digits "22120121212020021201212121222")],digits "20021220002122120121212122020"⟩,
    ⟨1,[],digits "2002020122002122120020200212"⟩,
    ⟨1,[],digits "202121220002122221201222012"⟩,
    ⟨1,[],digits "1220012200021221202002120"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200212")],digits "20021220002122120121212122020021221212"⟩,
    ⟨1,[],digits "200202012200212212002020021221201220"⟩,
    ⟨1,[],digits "2021212200021222212012220122012120"⟩,
    ⟨1,[],digits "12200122000212212020021200212212"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200212212000")],digits "2002122000212212012121212202002122121212"⟩,
    ⟨1,[],digits "20020201220021221200202002122120122012"⟩,
    ⟨1,[],digits "202121220002122221201222012201212002"⟩,
    ⟨1,[],digits "12200122000212212020021200212212012"⟩,
    ⟨1,[(14,digits "2212012121202002120121212121212002122120002122")],digits "2002122000212212012121212202002122121212122001220"⟩,
    ⟨1,[],digits "200202012200212212002020021221201220122012200212"⟩,
    ⟨1,[],digits "202121220002122221201222012201212002122120200"⟩,
    ⟨1,[],digits "122001220002122120200212002122120121220122"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200212212000212212000")],digits "2002122000212212012121212202002122121212122001220202"⟩,
    ⟨1,[],digits "200202012200212212002020021221201220122012200212"⟩,
    ⟨1,[],digits "202121220002122221201222012201212002122120200"⟩,
    ⟨1,[],digits "122001220002122120200212002122120121220122"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200212212000212212000")],digits "2002122000212212012121212202002122121212122001220202"⟩,
    ⟨1,[],digits "2002020122002122120020200212212012201220122002"⟩]
  | true => [
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨2,[(14,digits "221201212201222220212")],digits "2002121212"⟩,
    ⟨1,[],digits "200202020"⟩,
    ⟨1,[],digits "2021220"⟩,
    ⟨1,[],digits "12222"⟩,
    ⟨1,[(14,digits "221201212120200")],digits "20021220002122120"⟩,
    ⟨1,[],digits "2002020122002122"⟩,
    ⟨1,[],digits "20212122000"⟩,
    ⟨1,[],digits "122001220"⟩,
    ⟨1,[(14,digits "221201212120200212012")],digits "20021220002122120121212"⟩,
    ⟨1,[],digits "20020201220021221200"⟩,
    ⟨1,[],digits "20212122000212222"⟩,
    ⟨1,[],digits "122001220002122"⟩,
    ⟨1,[(14,digits "221201212120200212012121212")],digits "2002122000212212012121212202"⟩,
    ⟨1,[],digits "20020201220021221200202002"⟩,
    ⟨1,[],digits "202121220002122221201222"⟩,
    ⟨1,[],digits "122001220002122120200"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200")],digits "2002122000212212012121212202002122"⟩,
    ⟨1,[],digits "20020201220021221200202002122120"⟩,
    ⟨1,[],digits "20212122000212222120122201220"⟩,
    ⟨1,[],digits "12200122000212212020021200212"⟩,
    ⟨1,[(14,digits "2212012121202002120121212121212002122120")],digits "2002122000212212012121212202002122121212"⟩,
    ⟨1,[],digits "20020201220021221200202002122120122012"⟩,
    ⟨1,[],digits "202121220002122221201222012201212002"⟩,
    ⟨1,[],digits "12200122000212212020021200212212012"⟩,
    ⟨1,[(14,digits "2212012121202002120121212121212002122120002122")],digits "2002122000212212012121212202002122121212122001220"⟩,
    ⟨1,[],digits "2002020122002122120020200212212012201220122002"⟩]

set_option maxHeartbeats 26000000

theorem regrow (b : Bool) : Panel (register b) (marker 0) (tape recharge) 532 (28+b.toNat) := by
  have h : valid (marker 0) (register b) recharge (resetRoute b)=true ∧ charge (resetRoute b)=28+b.toNat := by
    cases b <;> decide +kernel
  rw [←h.2]
  exact verify h.1

theorem count_add {p : Tape → Tape} {m q : Nat}
    (g : Panel u v p m (k+q)) (hn : 2≤n) (h : Delayed x n i u)
    (d : drop x n=p (reserve k s)) :
    Delayed (steps x (12*k)) (n+m) (i+q) v ∧ drop (steps x (12*k)) (n+m)=s := by
  have e : drop (steps x (12*i)) n=p (fillTrace (stack i) (reserve k s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,g.shift]
  obtain ⟨a,b⟩ := g.issue hn h.mark e
  have t := g.through h.pulses e
  have f : Distance x (n+m) (k+(i+q)) := by
    rw [Distance,show k+(i+q)=i+(k+q) by omega,Nat.mul_add,steps_add,Nat.add_comm (12*i),
        Profile.join,reverse_cancel,show trace _ _ _=_ from a,
        show trace _ _ _=_ from t,Nat.add_comm i,←append_train]
  refine ⟨⟨f.split.2,?_⟩,?_⟩
  · rw [←steps_add,←Nat.mul_add,show k+(i+q)=i+(k+q) by omega,Nat.mul_add,steps_add]
    exact b
  · rw [Repeat.before,show trace _ _ _=stack k from f.split.1,g.after d,reserve,Repeat.packed]

def reset (s : Tape) := tape recharge (reserve 28 s)

theorem restore (hn : 2≤n) (h : Delayed x n i (register z)) (d : drop x n=reset s) :
    Ready (steps x 336) (n+532) (i+z.toNat) 0 ∧ drop (steps x 336) (n+532)=s :=
  count_add (regrow _) hn h d

end Trail

end Rule30.Grid.Revisit.Majority
