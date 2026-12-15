import Rule30.TwoFiveJointMachine

/-!
A guarded bit starts one of two right-moving geometric markers.
The same 82 cells serve both values. Arbitrary higher material
is allowed. The two markers are separated by a phase offset.
-/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Gapped (Band)
open Ruler (frame)

def stop (n : Nat) : Int := 5521+116352*n
def pin (n : Nat) := stop n+65
def patch : Nat := 360238933963394386779537

def pad (n : Nat) : Row := fun j =>
  if j<stop n-17 then stock 15 j else patch.testBit (j-(stop n-17)).toNat

def Feed (x : Row) (n : Nat) :=
  (∀ i, 201≤i → i<pin n → x i=pad n i) ∧ x (pin n+1)=true

def elapsed (q : Bool) : Nat := if q then 22 else 43
def offset (q : Bool) : Int := if q then 29 else 0

private def raw (q : Bool) : Band :=
  ⟨170, if q then 1150305394974056438539560123786734126232240225378635
    else 776160975817345291479416806611365673200321494376779⟩

private theorem input (q : Bool) (i : Fin 168) :
    (raw q).word.testBit i.val=
      if i.val<86 then bit (22+i.val) else patch.testBit (i.val-86) := by
  decide +revert +kernel

private theorem head (q : Bool) :
    (raw q).word.testBit 168=q ∧ (raw q).word.testBit 169=true := by
  cases q <;> decide +kernel

set_option maxHeartbeats 12000000 in
private theorem output (q : Bool) (i : Fin 134) :
    (i.val:Int)≤104+offset q →
    ((raw q).after (elapsed q)).Shows i.val
      (if (i.val:Int)=103+offset q then false else bit (22+11*↑(elapsed q)+i.val)) := by
  decide +revert +kernel

variable {x : Row} {n : Nat} {q : Bool}

private theorem finite (h : Feed x n) (hq : x (pin n)=q) :
    (raw q).Has x (stop n-103) := by
  intro i hi
  change i<170 at hi
  have len : 5521≤stop n := by unfold stop;omega
  by_cases low : i<168
  · have a := input q ⟨i,low⟩
    dsimp only at a
    rw [h.1 _ (by omega) (by unfold pin;omega),a,pad]
    by_cases small : i<86
    · rw [if_pos (by omega),if_pos small,stock]
      exact bit.same (by unfold stop;omega)
    rw [if_neg (by omega),if_neg small,show (stop n-103+↑i-(stop n-17)).toNat=i-86 by omega]
  rcases (show i=168 ∨ i=169 by omega) with rfl|rfl
  · rw [show stop n-103+↑(168:Nat)=pin n by unfold pin;omega,hq,(head q).1]
  rw [show stop n-103+↑(169:Nat)=pin n+1 by unfold pin;omega,h.2,(head q).2]

theorem marker (h : Feed x n) (hq : x (pin n)=q) (i : Int) (lo : 201≤i)
    (hi : i≤stop n+offset q+1) :
    frame x (elapsed q) i=clear (stock (15+elapsed q)) (stop n+offset q) i := by
  have range : 0≤offset q ∧ offset q≤29 := by cases q <;> decide
  by_cases back : i<stop n-103
  · have bound : elapsed q≤43 := by cases q <;> decide
    rw [clear,if_neg (by omega),←phase]
    apply light_cone
    intro j hj hj'
    rw [h.1 j (by omega) (by unfold pin;omega),pad,if_pos (by omega)]
  let k := (i-(stop n-103)).toNat
  have fit : k<134 := by unfold k;omega
  have eq : stop n-103+k=i := by unfold k;omega
  have a := output q ⟨k,fit⟩ (by dsimp;omega)
  have u := ((finite h hq).run (elapsed q)).showBit a
  dsimp only at u
  rw [eq] at u
  simp only [u,clear,show (↑k:Int)=103+offset q ↔ i=stop n+offset q by omega]
  split
  · rfl
  rw [stock]
  apply bit.same
  unfold stop at eq
  omega

end Rule30.Two.Feedback.Five.Rearm
