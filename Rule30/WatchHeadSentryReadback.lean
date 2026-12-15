import Rule30.WatchHeadSentryProof

/-! Connecting a recovered physical bit to the first literal flag and the subsequent 01 detector. The twenty tick values are unrolled only for kernel evaluation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def fast (y : Nat) := (Watched.tick true (Watched.tick true (Watched.tick true (Watched.tick true
    (Watched.tick false (Watched.tick false (Watched.tick false (Watched.tick true
    (Watched.tick true (Watched.tick false (Watched.tick false (Watched.tick true
    (Watched.tick false (Watched.tick true (Watched.tick true (Watched.tick true
    (Watched.tick true (Watched.tick true (Watched.tick true (Watched.tick true
    y))))))))))))))))))))

theorem fast_eq (y : Nat) : fast y=cycle y := rfl

def inspect (n : Nat) (ok : Nat → Bool) : Nat → Bool :=
  match n with
  | 0 => ok
  | i+1 => fun y => !active y && inspect i ok (fast y)

theorem inspect_eq (n : Nat) (ok : Nat → Bool) (y : Nat) :
    inspect n ok y=accept n ok y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [inspect,accept,ih,fast_eq]

def signalAt (x : Row) (n : Nat) (b : Bool) :=
  ∃ z, valid z ∧ active z=b ∧ run x (20*n)=installed z ∧ Silence false x (20*n)

theorem signalAt.pin {x : Row} {b : Bool} {n : Nat} (h : signalAt x n b) :
    run x (20*n+13) 29=b := by
  obtain ⟨z,a,e,g,_⟩ := h
  rw [run_add,g,Sentry.pin a,e]

theorem signalAt.same {x y : Row} {b c : Bool} {n : Nat}
    (h : signalAt x n b) (u : signalAt y n c) (i : Int) (l : i<29) :
    run x (20*n+13) i=run y (20*n+13) i := by
  obtain ⟨_,a,_,e,_⟩ := h
  obtain ⟨_,f,_,g,_⟩ := u
  rw [run_add,run_add,e,g]
  exact shared a f i l

theorem signalAt.flag {x : Row} {b : Bool} {n : Nat} (h : signalAt x n b) :
    ((!b)=true → ∀ t<20*n+20, ¬(alarm false).fires (run x t)) ∧
    (b=true → First false x (20*n+19)) := by
  obtain ⟨z,a,e,g,_,d⟩ := h
  have v (t : Nat) (u : 20*n≤t) :
      run x t=run (installed z) (t-20*n) := by rw [←g,←run_add,Nat.add_sub_of_le u]
  constructor
  · intro c t l
    by_cases w : t<20*n
    · exact d t w
    rw [v t (by omega)]
    exact missed a (by simpa [e] using c) false _ (by omega)
  intro f
  have y := accepted a (e.trans f) false
  refine ⟨by rw [run_add,g];exact y.1,?_⟩
  intro t l
  by_cases w : t<20*n
  · exact d t w
  rw [v t (by omega)]
  exact y.2 _ (by change t-20*n<19;omega)

def checkOutput (b : Bool) (n m z : Nat) :=
  (active z==b) && answer b n (word z 13) && answer (!b) m (word z 13 ^^^ 2^28)

theorem control {y : Nat} (v : valid y) {n m i : Nat} {b : Bool}
    (h : accept i (checkOutput b n m) y=true) :
    signalAt (installed y) i b ∧
    outcome (installed y) b (20*i+13+(7+10*n)) ∧
    outcome (flip (run (installed y) (20*i+13)) 29) (!b) (7+10*m) := by
  obtain ⟨z,a,e,g,r⟩ := through v h false
  rw [checkOutput,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  have s := (stage a 13 (by decide)).2
  have u : Watched.Control.Gap (installed z) 13 (build (Watched.Control.ground 13) (word z 13)) :=
    ⟨s,fun t l => baseline a t (by omega)⟩
  have k : Watched.Control.Gap (installed y) (20*i) (installed z) := ⟨g,r.1⟩
  refine ⟨⟨z,a,e.1.1,g,r⟩,chain (k.trans u) (tail e.1.2),?_⟩
  rw [run_add,g,s,show (29:Int)=1+↑(28:Nat) by decide,rev]
  exact tail e.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
