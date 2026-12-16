import Rule30.MovingReelHornDeck

/-!
For an arbitrary first high, identify its earliest selected sample
on the real run and test a single intervention there.
-/
namespace Rule30.MovingReel.Horn
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open Sieve (slot field image three program odd result)
open DoubleRelay.Bobbin.Track (emit)
open Bloom (Safe Quiet)

def residue (n : Nat) : Fin 4 := ⟨n%4,by omega⟩
def zeros (n : Nat) : Word := List.replicate n false
def contactAt (n : Nat) := n+localIndex (residue n)

variable {z y : Row} {n i : Nat} {u v w : Word}

theorem zeroRun (a : Open y) (n i : Nat) (w : Word) :
    run (field y i (zeros n++w)) (11*n)=field y (i+n) w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,List.cons_append,field,Nat.mul_succ,
      Nat.add_comm (11*n),run_add,show slot i false=none from rfl]
    have g := a.field (i+1) (zeros n++w)
    rw [←show zeros n=List.replicate n false from rfl,blank g.1 g.2,ih,show i+1+n=i+(n+1) by omega]

theorem before (n : Nat) (w : Word) :
    image (zeros n++true::w)=zeros n++(program++image w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons false) ih

theorem localContact (n : Nat) (w : Word) :
    (image (zeros n++true::w))[contactAt n]?=some true ∧ (contactAt n)%4=2 := by
  have d : localIndex (residue n)<4 := Nat.mod_lt _ (by decide)
  refine ⟨?_,by unfold contactAt localIndex residue;dsimp;omega⟩
  rw [before,List.getElem?_append_right (by simp [zeros,contactAt]),
    zeros,List.length_replicate,contactAt,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by change _<9;omega)]
  exact (by decide : ∀i : Fin 4,program[i.val]?=some true) ⟨_,d⟩

theorem causal (a : Fresh y) (p : odd v=zeros n++true::w) :
    let z := bank v y
    let i := contactAt n
    Quiet z ∧ three z i=true ∧ (∀k<i,three z k=false) ∧
      Rotor.Front.Pair.Compass.Queue.Flare.first
        (Sieve.flip (run z (11*i+9)) (-13)) (delay (residue n)) := by
  dsimp only
  have q : (result v)[contactAt n]?=some true ∧ contactAt n%4=2 := by
    rw [result,p];exact localContact n w
  have l : contactAt n<(result v).length := by
    apply Nat.lt_of_not_ge;intro e
    rw [List.getElem?_eq_none e] at q;exact Option.noConfusion q.1
  have d := streams a l
  refine ⟨(signal v a).2 (by rw [p];simp),?_,?_,?_⟩
  · rw [d.2.2.2,Option.some.inj (d.1.symm.trans q.1),decide_eq_true q.2];rfl
  · intro k g
    have r := streams a (Nat.lt_trans g l)
    rw [r.2.2.2]
    by_cases m : k<n
    · have f : (result v)[k]?=some false := by
        rw [result,p,before,List.getElem?_append_left (by simp [zeros,m]),zeros]
        simp [m]
      rw [Option.some.inj (r.1.symm.trans f),Bool.false_and]
    have x : ¬k%4=2 := by
      simp only [contactAt,localIndex,residue] at g
      omega
    rw [decide_eq_false x,Bool.and_false]
  have g := SafeOpen (guard v a).check
  rw [contactAt,show 11*(n+localIndex (residue n))+9=11*n+wait (residue n) by unfold wait;omega,
    bank,input,p,run_add,zeroRun g,Nat.zero_add,field]
  exact edit (g.1.field _ _) (residue n)

end Rule30.MovingReel.Horn
