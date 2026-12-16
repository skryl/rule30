import Rule30.WatchHeadCanalMeterThirteenSource

/-! On any admitted waiting orbit, either port can be tested on a
separate copy at any lap. The generated positive run is unedited. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

def startAt (x : Row) (j : Nat) :=
  splice (run x) (13*j) (trial (run x (13*j)) 1 true)
def flipTail (x : Row) (j : Nat) :=
  splice (run x) (13*j+7) (trial (run x (13*j+7)) (-2) false)

variable {x : Row} {j : Nat}

theorem Active.test (g : Active x) (a : Admitted x) (j : Nat) :
    (Drain (startAt x j) j ∧ Notified (startAt x j) j) ∧ Finish (flipTail x j) j := by
  have w := a.waitFor (j:=j+1) (fun i _ => g.low i)
  constructor
  · apply release (y:=startAt x j) _ _ (fun _ => splice.after _)
    · intro i l
      rw [Beating,startAt,splice.left l]
      exact g.2.1 i
    rw [startAt,splice.same]
    have h := (w.intact (t:=13*j) (by omega)).phase (u:=11) (by omega)
    refine ⟨?_,by simp [trial]⟩
    intro i
    rw [trial,if_neg (by omega),h]
  apply pairRelease (y:=flipTail x j) _ _ (fun _ => splice.after _)
  · intro i l
    rw [Beating,flipTail,splice.left l]
    exact g.2.1 i
  rw [flipTail,splice.same]
  exact (pairHigh ((w.intact (by omega)).phase (by omega))).set false

theorem live (n j : Nat) :
    let x := source n false
    Active x ∧ (Drain (startAt x j) j ∧ Notified (startAt x j) j) ∧
    Finish (flipTail x j) j := ⟨negative n,(negative n).test (installed n false) j⟩

theorem generated (n : Nat) :
    let x := source n true
    Released x (laps n) ∧ FirstAt (empty x) (laps n) ∧
    (∀j<laps n,Command (run x) (13*j) ∧ Command (run x) (13*j+7)) ∧
    Command (run x) (13*laps n) ∧ Command (run x) (13*laps n+7) ∧
    Command (run x) (13*laps n+13) := by
  have h := positive n
  exact ⟨h,h.empty,fun j l => (h.2.1 j l).commands,h.2.2.1.commands⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
