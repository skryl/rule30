import Rule30.ForwardLoomPhaseClock

/-! The two arms first decide if this sample counts. At equality
there is one possible positive launch, chosen by length alone. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state)
open ForwardLoom.Duel (Layout Outcome)
open Duel (raw address sense)

def signal (m n : Nat) := (plan m n).signal
def lag (m n : Nat) := 15+ForwardLoom.Duel.finish (plan m n).east (plan m n).west
def changed (m n : Nat) (b : Bool) := Copy.flip (opening m n b) (plan m n).tap

variable (m n : Nat) (b : Bool)

theorem positive : launch 0 (raw m m true)+age (Duel.size m m)=
    launch (address (Duel.size m m)) (Duel.payload m m true) := by
  rw [even]
  exact Duel.arrival m m true

theorem pair :
    opening m m false (plan m m).tap=(!sense (Duel.size m m)) ∧
    opening m m true (plan m m).tap=sense (Duel.size m m) := by
  have h := positive m
  rw [difference] at h
  rw [input,input,difference]
  exact separation (Duel.size m m) (launch 0 (raw m m false)) (age (Duel.size m m)) _ h

theorem bit : opening m m b (plan m m).tap=sense (Duel.size m m) ↔ b=true := by
  cases b
  · rw [(pair m).1]
    simp
  exact iff_of_true (pair m).2 rfl

theorem criterion :
    ForwardLoom.Duel.Accept (plan m n).east (plan m n).west (!(opening m n b (plan m n).tap)) ↔
      m≠n ∨ b=true := by
  rw [test]
  by_cases g : m=n
  · subst n
    rw [bit]
  exact iff_of_true (.inl g) (.inl g)

theorem result : Outcome (start m n b) (signal m n) (m≠n ∨ b=true) := by
  rw [←criterion,opening,installed]
  exact (plan m n).report _ (enough m n)

theorem report : Outcome (start m n b) (signal m n)
    (Reaches (CTS.initial program (raw m n b))) := by
  rw [Duel.source]
  exact result m n b

theorem exact : Prefix.alarm.eventually (start m n b) ↔ Reaches (CTS.initial program (raw m n b)) := by
  rw [Prefix.hears,Duel.source]
  by_cases h : m≠n ∨ b=true
  · exact iff_of_true ((result m n b).1 h).rings h
  exact iff_of_false ((result m n b).2 h) h

theorem observer : Prefix.alarm.eventually (start m n b) ↔
    ∃ i,(clock m n b).RawReport (shape program) 3 i 0 :=
  (exact m n b).trans ((clock m n b).rawObserver (p:=target) (calibrated m n b).2.2 rfl)

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => Prefix.alarm.eventually (code.row w)) := by
  apply Duel.notRegular
  intro m n
  change Prefix.alarm.eventually (start m n false) ↔ _
  rw [exact,Duel.source]
  simp

theorem time : signal m n=ticks (Duel.size m n)+15+
    286*min (distance (Duel.size m n) m) (distance (Duel.size m n) n)+(if m=n then 53 else 42) := by
  change ticks (Duel.size m n)+(15+ForwardLoom.Duel.finish (distance (Duel.size m n) m)
    (distance (Duel.size m n) n))=_
  simp only [ForwardLoom.Duel.finish,ForwardLoom.Duel.arrive,same,Nat.add_assoc]

end Rule30.SparseTag.Tuned
