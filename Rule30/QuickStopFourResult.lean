import Rule30.QuickStopFourTrial

/-! Each intervention rejects every marked parse at the original
command date and permanently restores the site-3 oscillator.
The comparison uses three fixed coordinates in the moving frame. -/
namespace Rule30.Quick.Stop.Free.Port.Loop
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry.Anchor.Duet (edit)
open Port.Queue (Denied)
open Fast (Clock Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

def attempt (s : Tape) (d t e : Nat) : Row :=
  fun i => Flare.Retry.Anchor.Duet.edit (start s) d (49+↑e+↑d) t (i+↑t)

def Reject (s : Tape) (d t e : Nat) :=
  ¬Four.Mark (clock s) 2 0 (attempt s d t e) ∧ Denied (start s) d (48+e+d)

def changed (s : Tape) (d t e : Nat) :=
  walk (walk (word s) d ^^^ 2^e) (t-d)

theorem change {s : Tape} {d t e : Nat} (p : d≤t) :
    Top (attempt s d t e) 49 (changed s d t e) := by
  let y := Flare.Copy.flip (run (start s) d) (49+↑e+↑d)
  have q : Top y (49+↑d) (walk (word s) d ^^^ 2^e) := by
    intro i
    have f := (upper s).run d i
    rw [frame] at f
    rw [show (49:Int)+↑d+↑i=49+↑i+↑d by omega]
    unfold y
    rw [Flare.Copy.flip,f,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases w : i=e
    · subst i
      rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  intro i
  rw [attempt,Flare.Retry.Anchor.Duet.edit,if_neg (by omega),changed,←q.run (t-d) i,
    frame,show (49:Int)+↑d+↑i+↑(t-d)=49+↑i+↑t by omega]

def test (s : Tape) (z n i : Nat) :=
  z.testBit i≠(walk (word s) (2*n)).testBit i

private theorem no {s : Tape} {d t e j k : Nat}
    (p : d≤t)
    (a : (clock s).tap 6=72)
    (b : (clock s).E%4=2)
    (c : (clock s).E+j=48)
    (g : (clock s).E+k=64)
    (u : test s (changed s d t e) 1 33)
    (v : test s (changed s d t e) j 27)
    (w : test s (changed s d t e) k 25)
    (h : Denied (start s) d (48+e+d)) : Reject s d t e := by
  have q (n i : Nat) (f : test s (changed s d t e) n i) :
      attempt s d t e (49+↑i)≠(clock s).row n (49+↑i) := by
    rw [change p i]
    change _≠frame (start s) (2*n) (49+↑i)
    rw [(upper s).run]
    exact f
  refine ⟨Four.reject ?_ ?_ ?_,h⟩
  · exact ⟨1,_,by change (_+1)%4=3;omega,by rw [second];decide,by
      change (49:Int)+↑(33:Nat)≤84;decide,q 1 33 u⟩
  · exact ⟨j,_,by rw [c],by rw [a];decide,by
      change (49:Int)+↑(27:Nat)≤84;decide,q j 27 v⟩
  exact ⟨k,_,by rw [g],by rw [a];decide,by
    change (49:Int)+↑(25:Nat)≤84;decide,q k 25 w⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

private theorem child6 : (clock child).tap 6=72 :=
  (clock child).locate ((upper _).higher 23) 6
    (by rw [show (clock child).P=2 from rfl];decide +kernel)

private theorem direct6 : (clock direct).tap 6=72 :=
  (clock direct).locate ((upper _).higher 23) 6
    (by rw [show (clock direct).P=2 from rfl];decide +kernel)

theorem writer_reject : Reject child 4 204 30 := by
  refine no (j:=38) (k:=54) (by decide) child6 rfl rfl rfl ?_ ?_ ?_ writer_denied
  all_goals unfold test;decide +kernel

theorem child_reject : Reject child 204 204 27 := by
  refine no (j:=38) (k:=54) (by decide) child6 rfl rfl rfl ?_ ?_ ?_ child_denied
  all_goals unfold test;decide +kernel

theorem direct_reject : Reject direct 20 20 27 := by
  refine no (j:=10) (k:=26) (by decide) direct6 rfl rfl rfl ?_ ?_ ?_ direct_denied
  all_goals unfold test;decide +kernel

end Rule30.Quick.Stop.Free.Port.Loop
