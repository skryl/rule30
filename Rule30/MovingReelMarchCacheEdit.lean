import Rule30.MovingReelMarchCacheSeed

/-!
The hidden record is causal. Editing one cell in any waiting row
reverses the eventual reading even if more waits still intervene.
The edited run is a separate diagnostic.
-/
namespace Rule30.MovingReel.March.Cache
open Drive (Program skip)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)

def marker (phase : Bool) : Nat := if phase then 14 else 17

def changed (z : Row) (i : Nat) (phase : Bool) : Row := fun j=>
  if j=position i+marker phase then !run z (26*i) j else run z (26*i) j

variable {p : Program} {z : Row} {i k : Nat} {b phase : Bool}

theorem At.readAfter (a : At p z i 19 (hidden b phase))
    (w : ∀j<k,p (i+j)=some keep) (s : p (i+k)=some sense) :
    run z (26*(i+k+1)) (position (i+k+1)+12)=b := by
  induction k generalizing i phase with
  | zero => exact (a.senseStep s).literal
  | succ k ih =>
    have c := a.keepStep (w 0 (by omega))
    rw [show i+k.succ+1=i+1+k+1 by omega]
    apply ih c
    · intro j l
      rw [show i+1+j=i+(j+1) by omega]
      exact w _ (by omega)
    rw [show i+1+k=i+k.succ by omega];exact s

theorem At.switched (a : At p z i 19 (hidden b phase)) :
    At (skip p i) (view (changed z i phase) (position i)) 0 19 (hidden (!b) phase) := by
  have e (x : Row) : station x 0=x := by
    rw [station,Nat.mul_zero,run,show position 0=0 by decide]
    funext j;simp [view]
  constructor
  · rw [e,show skip (skip p i) 0=skip p i by funext j;simp [skip]]
    intro j l
    rw [view,changed,if_neg (by omega)]
    exact a.west j l
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<19
  · rw [Center.word_bit _ _ l,show hidden (!b) phase=hidden b phase ^^^ 2^(marker phase) by
      cases phase <;> cases b <;> decide +kernel,Nat.testBit_xor,Nat.testBit_two_pow,
      ←a.data,Center.word_bit _ _ l,station,view,view,changed]
    by_cases f : marker phase=j
    · subst j;simp
    simp [f,show position i+↑j≠position i+↑(marker phase) by omega]
  have u : hidden (!b) phase<2^19 := by cases phase <;> cases b <;> decide +kernel
  rw [←Nat.mod_eq_of_lt (Center.Reverse.short ..),←Nat.mod_eq_of_lt u,
    Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_false l,Bool.false_and,Bool.false_and]

theorem At.diagnostic (a : At p z i 19 (hidden b phase))
    (w : ∀j<k,p (i+j)=some keep) (s : p (i+k)=some sense) :
    run z (26*(i+k+1)) (position (i+k+1)+12)=b ∧
    run (changed z i phase) (26*(k+1)) (position (i+k+1)+12)=(!b) := by
  have g := a.switched.readAfter (k:=k) (fun j l=>by rw [Nat.zero_add];exact w j l)
    (by rw [Nat.zero_add];exact s)
  rw [Nat.zero_add,view_run,view,show position i+(position (k+1)+12)=position (i+k+1)+12 by
    unfold position;omega] at g
  exact ⟨a.readAfter w s,g⟩

end Rule30.MovingReel.March.Cache
