import Rule30.WatchHeadCanalSproutContact
import Rule30.WatchHeadCanalSproutCross
import Rule30.WatchHeadCanalSproutUnique

/-! The two reference samples alone are insufficient. Both
positive pairs also occur on permanently quiet installations.
An off-date edit can report despite loss of the reference parse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat) (a : Bool)

def sample (b c d : Bool) :=
  run (place n a b c) (trigger d) (root n+↑(20:Nat)+↑(trigger d))

theorem activePair (d : Bool) : sample n a true false d=(a==d) := by
  have e : sample n a true false d=(sender n a true false).row (hit d) (root n+↑(20:Nat)) := rfl
  rw [e,readAt]
  cases a <;> cases d <;> decide +kernel

theorem quietPair (c d : Bool) : sample n a false c d=(if c then a else !(a==d)) := by
  have e : sample n a false c d=(sender n a false c).row (hit d) (root n+↑(20:Nat)) := rfl
  rw [e,readAt]
  cases a <;> cases c <;> cases d <;> decide +kernel

theorem alias :
    (∀ d, sample n a true false d=sample n (!a) false false d) ∧
    Watched.Control.First (place n a true false) (stamp n a) ∧
    ¬Watched.alarm.eventually (place n (!a) false false) := by
  refine ⟨?_,report n a,silent n (!a) false⟩
  intro d
  rw [activePair,quietPair]
  cases a <;> cases d <;> decide

theorem offDate :
    let x := sender n a true false
    let t := trigger (!a)
    let y := Fork.cut x 10 t
    let p := x.tap 10+↑t
    run x.x t p=false ∧ y p=true ∧
    Watched.Control.First y (stamp n true-t) := by
  intro x t y p
  have h : run x.x t p=false := by
    unfold p x
    rw [finalTap]
    change sample n a true false (!a)=false
    rw [activePair]
    cases a <;> decide
  refine ⟨h,(Fork.flipValue x 10 _).trans (by rw [h];rfl),?_⟩
  unfold y x
  rw [link n a t (finalTap n a)]
  unfold t
  cases a
  · rw [show stamp n true-trigger (!false)=3405172+129*n by simp [stamp,trigger,hit,born,first];omega]
    exact crossLate n
  rw [show stamp n true-trigger (!true)=3405168+129*n by simp [stamp,trigger,hit,born,first];omega]
  exact crossEarly n

theorem offDateLimit :
    let x := sender n false true false
    let y := Fork.cut x 10 6546
    run y 4 (x.tap 10+↑(6550:Nat))=false ∧
    ¬x.Mark 4 3 (Fork.viewed x 10 6546 4) ∧
    Watched.Control.First y (3405172+129*n) := by
  intro x y
  refine ⟨?_,lost n false (r:=10) (t:=6546) (by decide) (.inr rfl),?_⟩
  · have q := Fork.contrast (c:=x) (t:=6546) (d:=4) (r:=10) (m:=hit false) (by rw [rate];decide)
    have e := q.1
    rw [(generated n false).2.2] at e
    exact Bool.eq_false_iff.mpr e
  unfold y x
  rw [link n false _ (finalTap n false)]
  exact crossLate n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
