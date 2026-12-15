import Rule30.ForwardLoomHistoryClock

/-! A single spacetime code for the whole family. The extra
spacing is shared and preserves comparison, parity and timing. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open ForwardLoom.Duel (Layout Outcome Accept)
open Duel (raw)
open Sync (distance ticks reserve)

def signal (m n : Nat) := (plan m n).signal
def opening (m n : Nat) (b : Bool) := snapshot m n b (ticks (Duel.size m n))
def changed (m n : Nat) (b : Bool) := Copy.flip (opening m n b) (plan m n).tap

variable (m n : Nat) (b : Bool)

theorem samePosition (N m n : Nat) : position N m=position N n ↔ m=n := by
  unfold position ForwardLoom.History.index
  exact ⟨fun e => Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_left_cancel e),
    fun e => by rw [e]⟩

theorem sameSite : (plan m n).east=(plan m n).west ↔ m=n := by
  simp only [plan,setup,Sync.layout,Sync.separate,samePosition]

theorem test (z : Bool) :
    Accept (plan m n).east (plan m n).west (!z) ↔ m≠n ∨ z=(plan m n).sense := by
  rw [Accept,ne_eq,sameSite]
  have p : ForwardLoom.Toggle.mark (plan m n).east=(plan m n).sense :=
    Sync.polarity (Duel.size m n) (position (Duel.size m n) m)
  rw [p]
  cases z <;> cases (plan m n).sense <;> simp

theorem result : Outcome (start m n b) (signal m n) (m≠n ∨ b=true) := by
  rw [←level,←test,snapshot,installed]
  exact (plan m n).report _ (enough m n)

theorem report : Outcome (start m n b) (signal m n) (Reaches (CTS.initial program (raw m n b))) := by
  rw [Duel.source]
  exact result m n b

theorem exact : Prefix.alarm.eventually (start m n b) ↔
    Reaches (CTS.initial program (raw m n b)) := by
  rw [Prefix.hears,Duel.source]
  by_cases h : m≠n ∨ b=true
  · exact iff_of_true ((result m n b).1 h).rings h
  exact iff_of_false ((result m n b).2 h) h

theorem observer : Prefix.alarm.eventually (start m n b) ↔
    ∃ i,(clock m n b).RawReport (shape program) 3 i 0 :=
  (exact m n b).trans ((clock m n b).rawObserver (p:=target) (loaded m n b) rfl)

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => Prefix.alarm.eventually (code.row w)) := by
  apply Duel.notRegular
  intro m n
  change Prefix.alarm.eventually (start m n false) ↔ _
  rw [exact,Duel.source]
  simp

theorem picture : opening m n b=(plan m n).picture [b] := by
  rw [opening,snapshot,installed]
  exact (plan m n).seenAt b (aligned m n b) (enough m n)

theorem exchange : changed m n b=opening m n (!b) := by
  funext i
  rw [changed,Copy.flip]
  split
  · rename_i h
    rw [h,opening,opening]
    apply Eq.symm
    apply Bool.eq_not_of_ne
    intro g
    have r := level m n (!b)
    rw [g,level] at r
    cases b <;> simp at r
  rename_i h
  rw [picture,picture]
  exact (plan m n).outside (plan m n) rfl rfl rfl _ _ _ h

theorem early {i : Nat} (h : i≤deadline (Duel.size m n)) :
    Sync.stamp m n b i<signal m n := by
  have a := Sync.bound m n b h
  have pad (N i : Nat) : reserve N≤distance N i := by unfold distance;omega
  have e : reserve (Duel.size m n)≤(plan m n).east := pad _ (position (Duel.size m n) m)
  have w : reserve (Duel.size m n)≤(plan m n).west := pad _ (position (Duel.size m n) n)
  rw [signal,Layout.signal,ForwardLoom.Duel.finish,ForwardLoom.Duel.arrive]
  omega

end Rule30.SparseTag.History
