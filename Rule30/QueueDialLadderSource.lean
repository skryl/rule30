import Rule30.QueueDialLadder
import Rule30.CopperFlagEncode

/-! The two remaining zeros are an exact source stop certificate.
The positive path empties two commands later. The other path never
reaches that certificate and keeps making fresh copies. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
open Compass.Pulse (Word)
open Flare.Focus.Path (live plus)
open Square (machine)

def stop (s : CTS.Config machine) := s.tape=[false,false]
def strobe (n : Nat) (b : Bool) := Binary.elapsed machine (tape n b)
def epoch (n : Nat) (b : Bool) := strobe n b (count n)

private theorem persists {s : CTS.Config machine} (q : CTS.halted s) (n : Nat) :
    CTS.halted (iterateSource CTS.next s n) := by
  have e : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at q
      rw [q];rfl
  induction n with
  | zero => exact q
  | succ n ih => rw [iterateSource,e];exact ih

theorem drains {s : CTS.Config machine} (h : stop s) :
    CTS.halted (iterateSource CTS.next s 2) := by
  cases s with
  | mk p w =>
    change w=[false,false] at h
    rw [h];rfl

variable (n : Nat) (b : Bool)

theorem forever (i : Nat) : ¬CTS.halted (state n true i) := by
  intro h
  have g := persists h (finish n)
  rw [state,←plus,Nat.add_comm,←state,square] at g
  exact Square.forever false _ g

theorem awake : live machine (tape n false) (count n+2) := by
  intro i l h
  have g := persists h (count n+1-i)
  rw [Flare.Focus.Path.state,←plus,show i+(count n+1-i)=count n+1 by omega] at g
  change (state n false (count n+1)).tape=[] at g
  rw [(generatedZero n).1] at g
  contradiction

theorem lives (i : Nat) (h : b=true ∨ i≤count n) :
    live machine (tape n b) (i+1) := by
  intro j l
  cases b
  · exact awake n j (by simp at h;omega)
  exact forever n j

theorem marked : stop (state n false (count n)) := checkpoint _ _

theorem avoid (i : Nat) (h : b=true ∨ i<count n) : ¬stop (state n b i) := by
  intro m
  have a := drains m
  rw [state,←plus,←state] at a
  cases b
  · exact awake n _ (by simp at h;omega) a
  exact forever _ _ a

theorem source :
    (Halts CTS.next CTS.halted (start n b) ↔ b=false) ∧
    (Halts CTS.next stop (start n b) ↔ b=false) := by
  cases b
  · exact ⟨iff_of_true ⟨_,(generatedZero n).2⟩ rfl,iff_of_true ⟨_,marked n⟩ rfl⟩
  exact ⟨iff_of_false (fun ⟨i,h⟩ => forever _ _ h) (by decide),
    iff_of_false (fun ⟨i,h⟩ => avoid n true i (Or.inl rfl) h) (by decide)⟩

theorem monotone (i j : Nat) (a : i≤j) : cost i b≤cost j b := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cost];omega

theorem progress (k : Nat) (h : k≤n+1) :
    state n b (finish n-cost k b)=init (seed k b) := by
  suffices ∀d : Nat,k+d=n+1 →
      state n b (finish n-cost k b)=init (seed k b) from this (n+1-k) (by omega)
  clear h
  intro d
  induction d generalizing k with
  | zero =>
    intro e
    rw [Nat.add_zero] at e
    rw [e,←clocked n b,Nat.add_sub_cancel,initial]
  | succ d ih =>
    intro e
    have z := ih (k+1) (by omega)
    rw [cost] at z
    have le : pass (k+1) b+cost k b≤finish n := by
      rw [←clocked n b]
      have m := monotone b (k+1) (n+1) (by omega)
      rw [cost] at m;omega
    rw [show finish n-cost k b=finish n-(pass (k+1) b+cost k b)+pass (k+1) b by omega,
      state,plus,←state,z,nextRound]

theorem rawAge :
    Binary.age 0 (tape n b)+epoch n b=Binary.age (count n) [b,false] := by
  let c : Fast.Clock := { QueueVeto.Generated.ref with E := Binary.age 0 (tape n b) }
  have e : Binary.age 0 (tape n b)+epoch n b=
      Binary.age (count n) (state n b (count n)).tape :=
    (Binary.reaches (c:=c) rfl
      (show live machine (tape n b) (count n) from
        fun j l => lives n b (count n) (Or.inr (Nat.le_refl _)) j (by omega))).2.1
  rwa [checkpoint] at e

theorem odd : epoch n b%2=1 := by
  have e := rawAge n b
  have u : Binary.age 0 (tape n b)%2=1 := Binary.digit 0 _
  have v : 2∣Binary.age (count n) [b,false] :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤count n by unfold count;omega))
      (Binary.aligned ..)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
