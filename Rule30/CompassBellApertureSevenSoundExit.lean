import Rule30.CompassBellApertureSevenSoundWire

/-! The last two east cells deliver either value into the oscillator.
These diagnostic edits specify the response on this command. The
permanent veto uses site four at its starting pulse. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Series
open Rotor.Front.Pair.Compass
open Queue.Tower (trial)
open Queue.Tower.Sentry.Canal

variable {x : Row} {s : CTS.Config plan.prog}

theorem contact (h : Lower x 0 11) :
    face (step x)=(false,false,true,!x 1) := by
  cases e : x 1
  · exact normal (h.next (by simp [Queue.Tower.Sentry.Canal.hit,e]))
  exact disturbed h ((Watched.alarm_iff _).mpr ⟨h.current.trans rfl,e⟩) rfl

theorem one (e : sim.Rel s x) (v : Bool) :
    let y := trial (run x 11) 1 v
    face y=beat 11 ∧ face (step y)=(false,false,true,!v) := by
  intro y
  have h : Lower y 0 11 := by
    intro i
    rw [show y=trial _ _ _ by rfl,trial,if_neg (by omega)]
    exact stable e (Nat.le_refl _) _
  exact ⟨normal h,(contact h).trans (by simp [y,trial])⟩

theorem two (e : sim.Rel s x) (v : Bool) :
    let y := trial (run x 10) 2 v
    face y=beat 10 ∧ face (step y)=beat 11 ∧
      step y 1=v ∧ face (step (step y))=(false,false,true,!v) := by
  intro y
  have h : Lower y 0 10 := by
    intro i
    rw [show y=trial _ _ _ by rfl,trial,if_neg (by omega)]
    exact stable e (by decide : 10≤11) _
  have z : y 1=false := by
    rw [show y=trial _ _ _ by rfl,trial,if_neg (by decide)]
    obtain ⟨a,j,g,_,rfl⟩ := e
    exact (Compare.Series.pair g).2.1
  have q := h.next (by simp [Queue.Tower.Sentry.Canal.hit,z])
  have u : y 0=false := h.current.trans rfl
  have p : step y 1=v := by
    rw [step,show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,z,u]
    simp [localRule,y,trial]
  exact ⟨normal h,normal q,p,(contact q).trans (by rw [p])⟩

theorem active (e : sim.Rel s x) (q : s.phase=plan.mark) :
    let b := !x 4
    s.tape.head?=some b ∧ run x 10 2=b ∧ run x 11 1=b ∧
    face (run x 12)=(false,false,true,!b) := by
  obtain ⟨a,c,d,_⟩ := head e q
  have y := Option.some.inj (d.symm.trans a)
  exact ⟨a,Option.some.inj (c.symm.trans a),y,(contact (stable e (Nat.le_refl _))).trans
    (by rw [y])⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Series
