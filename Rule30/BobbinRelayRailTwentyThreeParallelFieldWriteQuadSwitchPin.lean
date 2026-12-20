import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchHead

/-!
At tick 46 ray 39 contains the result. The rest of the receiver is prepared on both continuations, so a diagnostic overwrite leaves the hypotheses for all subsequent steps intact.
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

namespace Quad.Pulse.Switch
open Field.Link

variable {x s : Tape} {n m l w : Nat} {a t : Trace} {b c h z : Bool}

def Ready (x : Tape) (n : Nat) (h b c z : Bool) (s : Tape) : Prop :=
  Future x (n+39) (inputTrace h b) ∧ Window x (n+39) 77 (code b c z).testBit ∧
  drop x (n+116)=inlet s

theorem dispatch (hn : 2≤n) (f : Future x n (edge h)) (p : drop x n=board b c s) :
    Ready (steps x 46) n h b c (writeC h b c) s := by
  have q : Window x n 116 (header b c).testBit := by
    intro j l
    exact (congrFun p j).trans (if_pos l)
  have v : Window x (n+39) 77 (aft c).testBit := by
    have d : ∀b c : Bool, ∀j : Fin 77,
        (header b c).testBit (39+j.val)=(aft c).testBit j.val := by
      decide +kernel
    intro j l
    rw [Nat.add_assoc,q _ (by omega)]
    exact d b c ⟨j,l⟩
  have a := future hn q f
  have l : 4≤(entering h b).length := by cases h <;> cases b <;> decide
  have g := checkPrior h b c
  rw [past_irrelevant l _ _ _ (trace x (n+39) 4)] at g
  have e := examine_ok (l:=75) (by omega) v rfl a g
  have j : trace (steps x 46) (n+116) 46=pilot := by
    rw [Future,List.reverse_reverse,List.length_reverse] at e
    exact e
  have u : drop x (n+116)=rest s := by rw [Rec.split,p,board,Rec.tail]
  rw [entering] at a
  obtain ⟨r,t⟩ := Live.split a
  have y : (drive h b).length=46 := by cases h <;> cases b <;> rfl
  rw [At,y] at r
  rw [y] at t
  refine ⟨t,?_,by rw [Repeat.before,j,u,rest,Repeat.packed]⟩
  intro i hi
  change drop (steps x 46) (n+39) i=_
  have m := fillLocalMany (x:=drop x (n+39)) (y:=(aft c).testBit) v (drive h b) i hi
  rw [Repeat.before,r,m,Repeat.many_ok,←codeOk,Nat.testBit_mod_two_pow,decide_eq_true hi,
    Bool.true_and]

theorem pin (hn : 2≤n) (f : Future x n (edge h)) (p : drop x n=board b c s) :
    steps x 46 (n+39)=writeC h b c := by
  have g := (dispatch hn f p).2.1 0 (by decide)
  rw [Nat.add_zero] at g
  rw [g]
  cases b <;> cases c <;> cases h <;> rfl

private theorem setup (b c d z : Bool) (j : Fin 77) :
    (if j.val=0 then z else (code b c d).testBit j.val)=(code b c z).testBit j.val := by
  decide +revert +kernel

theorem Ready.assign (p : Ready x n h b c z s) (d : Bool) :
    Ready (RingScan.replace x (n+39) d) n h b c d s := by
  have g : ∀r<n+39,x r=RingScan.replace x (n+39) d r :=
    fun _ e => (if_neg (Nat.ne_of_lt e)).symm
  refine ⟨Stage.Race.Guard.agree (by omega) p.1 g,?_,?_⟩
  · intro j e
    simp only [RingScan.replace,show (n+39+j=n+39)=(j=0) by simp,p.2.1 j e]
    exact setup b c z d ⟨j,e⟩
  rw [←p.2.2]
  funext j
  rw [drop,drop]
  exact if_neg (by omega : n+116+j≠n+39)

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
