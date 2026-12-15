import Rule30.ForwardLoomStrideClock

/-! Common physical contact across every frame word of a given
length. Only the passive raw Queue clock uses the separate factor. -/
namespace Rule30.SparseTag.Sync
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open ForwardLoom.Duel (Layout Outcome Accept)
open ForwardLoom.Toggle (mark)
open Focus.Path (state live elapsed)
open Duel (raw)

def opening (m n : Nat) (b : Bool) := run (start m n b) (ticks (Duel.size m n))
def signal (m n : Nat) := (plan m n).signal
def changed (m n : Nat) (b : Bool) := Copy.flip (opening m n b) (plan m n).tap

variable (m n : Nat) (b : Bool)

theorem moving (i : Nat) (h : live program (raw m n b) (i+1)) :
    let c := clock m n b
    let z := elapsed program (raw m n b) i
    let s := state program (raw m n b) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row z) d ↔ d=t) ∧
        z+t=elapsed program (raw m n b) (i+1) ∧ c.State (CTS.next s) (z+t) :=
  Focus.Path.move (loaded m n b) rfl h

theorem endpoint :
    let s := plan m n
    let c := clock m n b
    let z := (Duel.plan m n b).age
    let a := state program (raw m n b) (Duel.index m n)
    c.State a z ∧ c.parse (c.row z) s.address a.tape=true ∧
      c.P*z=ticks (Duel.size m n) ∧ c.tap (s.address+1)+↑(ticks (Duel.size m n))=s.tap ∧
      opening m n b s.tap=c.row z (c.tap (s.address+1)) ∧
      a.tape=Duel.payload m n b := by
  dsimp only
  have g := Focus.Path.reaches (Duel.valid m n b)
  refine ⟨⟨_,g.1,?_⟩,?_,timing m n b,position m n b,?_,?_⟩
  · rw [Duel.age];exact g.2
  · rw [Duel.generated]
    exact ((clock m n b).parsed (Duel.arrival m n b) ..).mpr ⟨rfl,rfl⟩
  · rw [opening,active,Rotor.Front.Pair.Compass.Queue.Fast.Clock.row,
      Ruler.frame,timing,position]
  rw [Duel.generated];rfl

theorem picture : opening m n b=(plan m n).picture [b] := by
  rw [opening,installed]
  exact (plan m n).seenAt b (aligned m n b) (enough m n)

theorem bit : opening m n b (plan m n).tap=(plan m n).sense ↔ b=true := by
  rw [picture]
  exact (plan m n).level b

theorem separate (N m n : Nat) : distance N m=distance N n ↔ m=n := by
  unfold distance
  omega

theorem polarity (N m : Nat) : mark (distance N m)=Duel.sense N := by
  have e (u : Nat) (v : Bool) : mark (2*u+v.toNat)=v := by
    unfold mark
    cases v <;> simp <;> omega
  exact e (reserve N+m) (Duel.sense N)

theorem test (z : Bool) :
    Accept (plan m n).east (plan m n).west (!z) ↔ m≠n ∨ z=(plan m n).sense := by
  simp only [Accept,plan,layout,ne_eq,separate,polarity,Layout.sense,Duel.sense]
  cases z <;> cases Focus.sense (Focus.Path.seed program) (Duel.address (Duel.size m n)) <;> simp

theorem result : Outcome (start m n b) (signal m n) (m≠n ∨ b=true) := by
  rw [←bit,←test,opening,installed]
  exact (plan m n).report _ (enough m n)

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

theorem exchange : changed m n b=opening m n (!b) := by
  funext i
  rw [changed,Copy.flip]
  split
  · rename_i h
    rw [h]
    apply Eq.symm
    apply Bool.eq_not_of_ne
    intro g
    have r := bit m n (!b)
    rw [g,bit] at r
    cases b <;> simp at r
  rename_i h
  rw [picture,picture]
  exact (plan m n).outside (plan m n) rfl rfl rfl _ _ _ h

end Rule30.SparseTag.Sync
