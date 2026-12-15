import Rule30.CompassBellApertureSevenSoundPortPilotShift

/-! The first d digits decide whether generation d+2 is empty.
The whole test uses the same table for every digit and input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
open Compass.Pulse (Word)
open Flare.Focus
open Watched.Control.Seven.Edge

theorem digits (m n d : Nat) : (atDepth m n (d+2)).2=[] ↔ m%2^d≠n%2^d := by
  induction d generalizing m n with
  | zero => exact iff_of_false (waiting m n) (by simp;omega)
  | succ d ih =>
    rw [Nat.pow_succ',Nat.mod_mul,Nat.mod_mul (x:=n)]
    by_cases q : m%2=n%2
    · have a : atDepth m n (d+1+2)=atDepth (m/2) (n/2) (d+2) :=
        advance (equal m n q) (d+2)
      rw [a,ih]
      omega
    exact iff_of_true (apart m n d q) (by omega)

def result (w : Word) (d : Nat) : State :=
  (index program d w%12,(endAt program d w).tape)

theorem successor (w : Word) (d : Nat) : result w (d+1)=step (result w d) := by
  let i := index program d w
  let v := (endAt program d w).tape
  have a : index program (d+1) w=i+v.length := countStep program w d
  have g : (endAt program (d+1) w).tape=emit i v := by
    rw [endAt,a]
    exact reached (live program d w)
  have q : emit i v=emit (i%12) v := phaseEq (by omega) v
  rw [result,a,g,q]
  exact Prod.ext (show (i+v.length)%12=(i%12+v.length)%12 by omega) rfl

theorem advanceRun (x : State) (d : Nat) :
    runFrom x (d+1)=step (runFrom x d) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => exact ih (step x)

theorem cut (m n d : Nat) : result (tape m n) d=atDepth m n d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [successor,ih,atDepth,atDepth,advanceRun]

theorem branch (m n d : Nat) :
    CTS.halted (endAt program (d+2) (tape m n)) ↔ m%2^d≠n%2^d := by
  change (result (tape m n) (d+2)).2=[] ↔ _
  rw [cut,digits]

def field (d s m n : Nat) := board program (d+2) s (tape m n)

theorem test (d s m n : Nat) : Sound.Failed (field d s m n) ↔ m%2^d≠n%2^d := by
  rw [field,Pilot.empty,branch]

theorem miss {d m n : Nat} (s : Nat) (q : m%2^d=n%2^d) :
    Sound.Rings (field d s m n) ∧ ¬PacketSeen (field d s m n) :=
  no _ _ _ _ (fun e => (branch m n d).mp e q)

theorem hit {d m n : Nat} (s : Nat) (q : m%2^d≠n%2^d) :
    let t := date program (d+2) s (tape m n)
    let x := field d s m n
    let b := position program (d+2) s (tape m n)
    Return.Ready (run x (t+55)) (Latch.distance t (13*s)) ∧
      Sound.Break x (loss program (d+2) s (tape m n)) ∧
      ∀k,Sound.face (run (trial (run x t) b false) k)=Sound.beat (t+k) :=
  yes _ _ _ _ ((branch m n d).mpr q)

theorem all (m n : Nat) :
    Halts CTS.next CTS.halted (CTS.initial program (tape m n)) ↔ m≠n := by
  constructor
  · rintro ⟨i,g⟩ e
    exact (branch m n i).mp (after _ _ (i:=i) (by omega) g) (by rw [e])
  intro h
  have a : m<2^(m+n) := Nat.lt_of_le_of_lt (by omega : m≤m+n) Nat.lt_two_pow_self
  have b : n<2^(m+n) := Nat.lt_of_le_of_lt (by omega : n≤m+n) Nat.lt_two_pow_self
  refine ⟨_,(branch m n (m+n)).mpr ?_⟩
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

def width (w : Word) := Nat.log2 (w.length/6)+1

def boardOf (s : Nat) (w : Word) := board program (width w+2) s w

theorem decideAll (s m n : Nat) :
    Sound.Failed (boardOf s (tape m n)) ↔
      Halts CTS.next CTS.halted (CTS.initial program (tape m n)) := by
  rw [boardOf,Pilot.empty,branch,all]
  have q := size m n
  have a : m<2^width (tape m n) :=
    Nat.lt_of_le_of_lt (by omega : m≤(tape m n).length/6) Nat.lt_log2_self
  have b : n<2^width (tape m n) :=
    Nat.lt_of_le_of_lt (by omega : n≤(tape m n).length/6) Nat.lt_log2_self
  rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
