import Rule30.CopperDuoQuiet

/-! All equal-length input continuations behind the same prefix share every
launch date up to and including the first command beyond that prefix. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

theorem remaining (p : CTS.Program) (u : Word) (k : Nat) (l : k≤u.length) :
    ∃v z, k+v.length=u.length ∧
      ∀w : Word,state p (u++w) k=Queue.Flare.Focus.cfg p (3*k) (v++w++z) := by
  induction k with
  | zero =>
    refine ⟨u,[],by omega,?_⟩
    intro w
    rw [List.append_nil]
    rfl
  | succ k ih =>
    obtain ⟨v,z,f,h⟩ := ih (by omega)
    cases v with
    | nil => simp at f;omega
    | cons b v =>
      rw [List.length_cons] at f
      refine ⟨v,z++Queue.Binary.emit p k b,by omega,?_⟩
      intro w
      rw [successor,h,List.cons_append,List.cons_append,Queue.Flare.Focus.step,
        show 3*(k+1)=3*k+3 by omega,List.append_assoc (v++w)]
      rfl

private theorem splitAge (v w z : Word) (k : Nat) :
    age k (v++w++z) =
      age k v+2^(k+v.length)*(2*body w)+2^(k+(v.length+w.length))*(2*body z) := by
  simp only [age,Queue.Binary.appended,List.length_append,Nat.pow_add,Nat.mul_add]
  simp only [Nat.mul_assoc,Nat.mul_left_comm _ 2]
  omega

theorem shared (p : CTS.Program) (u w w' : Word) (k : Nat) (l : k≤u.length)
    (g : w.length=w'.length) :
    elapsed p (u++w) k=elapsed p (u++w') k := by
  obtain ⟨v,z,f,h⟩ := remaining p u k l
  have a (w : Word) : age 0 (u++w) = age 0 u+2^u.length*(2*body w) := by
    simpa [body] using splitAge u w [] 0
  rw [elapsed,elapsed,h,h]
  change age k (v++w++z)-age 0 (u++w)=age k (v++w'++z)-age 0 (u++w')
  rw [splitAge,splitAge,a,a,f,g]
  omega

def strobe (n : Nat) (a b : Bool) := elapsed program (input n a b)
def epoch (n : Nat) := strobe n false false (count n)

variable (n : Nat)
theorem common (a b : Bool) (i : Nat) (l : i≤count n) :
    strobe n a b i=strobe n false false i :=
  shared program (prefixWord n) [a,b] [false,false] i (by rw [prefixLength];exact l) rfl

theorem odd : epoch n%2=1 := by
  let w := input n false false
  let c : Clock := { QueueVeto.Generated.ref with E := age 0 w }
  have e : age 0 w+epoch n=age (count n) (state program w (count n)).tape :=
    (Queue.Binary.reaches (c:=c) rfl
      (show live program w (count n) from fun j l => alive n false false j (by omega))).2.1
  have u : age 0 w%2=1 := Queue.Binary.digit 0 w
  have v : 2∣age (count n) (state program w (count n)).tape :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤count n by unfold count;omega))
      (Queue.Binary.aligned ..)
  omega

def scale := calibrate (odd n) (count n+300)
def setup := layout (count n) (scale n)

theorem timing (a b : Bool) :
    1+(scale n).P*strobe n a b (count n)=Loop.span (setup n) := by
  rw [common _ _ _ _ (Nat.le_refl _)]
  exact synchronized _ _

end Rule30.Copper.Duo
