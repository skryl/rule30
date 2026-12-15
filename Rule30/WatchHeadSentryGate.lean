import Rule30.WatchHeadSentryDrive

/-! A direct one-cell input, guarded independently of the input. Copies with one edited cell are diagnostic only. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def permit (a b c d e f g : Bool) : Bool :=
  a && !b && !c && d && ((!e && f) || (e && !f && !g))

def armed (x : Row) :=
  permit (x 29) (x 30) (x 31) (x 32) (x 34) (x 35) (x 36)=true

def openGate (y : Nat) :=
  permit (y.testBit 0) (y.testBit 1) (y.testBit 2) (y.testBit 3)
    (y.testBit 5) (y.testBit 6) (y.testBit 7)

theorem arms (y : Nat) : armed (installed y) ↔ openGate y=true := by
  change permit (installed y (29+↑(0:Nat))) (installed y (29+↑(1:Nat)))
    (installed y (29+↑(2:Nat))) (installed y (29+↑(3:Nat))) (installed y (29+↑(5:Nat)))
    (installed y (29+↑(6:Nat))) (installed y (29+↑(7:Nat)))=true ↔ _
  simp only [loaded,openGate]

theorem trigger (y : Nat) : active y=(openGate y && y.testBit 4) := by
  have h : ∀ x : Fin 256, active x.val=(openGate x.val && x.val.testBit 4) := by
    decide +kernel
  have e : active (y%2^8)=active y := by
    simp only [active,show y%2^8%128=y%128 by omega,show y%2^8%256=y%256 by omega]
  have g := Watched.initial y 8
  rw [openGate,←e,g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),
    g 4 (by decide),g 5 (by decide),g 6 (by decide),g 7 (by decide)]
  exact h ⟨_,by omega⟩

theorem selected (y : Nat) :
    active y=true ↔ armed (installed y) ∧ installed y 33=true := by
  rw [trigger,arms,Bool.and_eq_true,show (33:Int)=29+↑(4:Nat) by decide,loaded]

def put (y : Nat) (b : Bool) := if y.testBit 4=b then y else y ^^^ 16

theorem setBit (y : Nat) (b : Bool) (i : Nat) :
    (put y b).testBit i=if i=4 then b else y.testBit i := by
  unfold put
  split
  · split <;> simp_all
  rw [Nat.testBit_xor,show 16=2^4 by decide,Nat.testBit_two_pow]
  by_cases v : i=4
  · subst i;cases b <;> simp_all
  simp [v,Ne.symm v]

theorem unchanged {y : Nat} (h : valid y) (b : Bool) : valid (put y b) := by
  have a : Watched.Match (put y b) y 4 := fun i e => by rw [setBit,if_neg (by omega)]
  unfold valid
  rw [show 16=2^4 by decide,a.clip]
  exact h

theorem trialRow (y : Nat) (b : Bool) :
    trial (installed y) 33 b=installed (put y b) := by
  funext i
  by_cases e : 29≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i=29+↑j := ⟨(i-29).toNat,by omega⟩
    rw [trial,loaded,loaded,setBit]
    split <;> split <;> first | rfl | omega
  rw [trial,if_neg (by omega),installed,installed,build,build]
  split
  · rfl
  have a : pack y%2^28=pack (put y b)%2^28 := by unfold pack core;omega
  rw [Watched.initial (pack y) 28 _ (by omega),a,←Watched.initial (pack (put y b)) 28 _ (by omega)]

theorem independent {x : Row} (h : armed x) (b : Bool) : armed (trial x 33 b) := by
  simp [armed,trial] at h ⊢
  exact h

theorem branch {y : Nat} (h : valid y) (g : armed (installed y)) (q : Bool) :
    First q (trial (installed y) 33 true) (delay q) ∧
    (∀ t<20, ¬(alarm q).fires (run (trial (installed y) 33 false) t)) ∧
    ∃ z, valid z ∧ run (trial (installed y) 33 false) 20=installed z := by
  have e : active (put y false)=false := by
    rw [Bool.eq_false_iff,Ne,selected,←trialRow];simp [trial]
  have f : active (put y true)=true := by
    rw [selected,←trialRow]
    exact ⟨independent g _,by simp [trial]⟩
  rw [trialRow,trialRow]
  exact ⟨accepted (unchanged h _) f _,missed (unchanged h _) e _,_,runCycle (unchanged h _) e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
