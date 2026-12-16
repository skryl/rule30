import Rule30.DoubleRelayBobbinTrackPulseDuetField

/-! Two independent generated singletons, received on one stationary
column. The second reading tests equality, even under both diagnostic
replacements. The date carries a separate, input-dependent signal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
set_option Elab.async false

def decode (v : Nat → Bool) : Bool × Bool := (!v 885,v 885 ^^ v 1335)

variable {x : Row} {a b : Bool}

theorem clock (h : Prepared a b x) (c d : Bool) (t : Nat) :
    Plan.first (trial x c d) t ↔ t%18=0 :=
  Loop.appointments (follows x c d) h.1 t

theorem heard (h : Prepared a b x) (c d : Bool) :
    trial x c d 885 2=(!c) ∧ trial x c d 1335 2=(c == d) := by
  have f := follows x c d
  have g : (Loop.plan false).Installed (trial x c d 0) := h.1
  exact ⟨(f.pin g (Loop.ask false 49)).trans (pins h c d).1,
    (f.pin g (Loop.ask false 74)).trans (pins h c d).2⟩

theorem recover (h : Prepared a b x) (c d : Bool) :
    decode (fun t => trial x c d t 2)=(c,d) := by
  simp only [decode,(heard h c d).1,(heard h c d).2]
  cases c <;> cases d <;> rfl

theorem timing (h : Prepared a b x) (c d : Bool) :
    Loop.date false (trial x c d) 74=(if a && b && (c == d) then 1332 else 1340) := by
  simp only [Loop.date,Plan.arrive,show (Loop.plan false).pair=true by rfl,
    show Loop.span false*74=1332 by rfl,show 1332+8=1340 by rfl,late h]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem unedited (h : Prepared a b x) :
    run x 885 2=(!a) ∧ run x 1335 2=(a == b) ∧
    Loop.date false (run x) 74=(if a && b then 1332 else 1340) := by
  have y := heard h a b
  have z := timing h a b
  rw [intact h] at y z
  refine ⟨y.1,y.2,z.trans ?_⟩
  cases a <;> cases b <;> rfl

theorem meaning (h : Prepared a b x) :
    (run x 885 2=true ↔ Halts CTS.next CTS.halted (initial a)) ∧
    (run x 1335 2=true ↔
      (Halts CTS.next CTS.halted (initial a) ↔ Halts CTS.next CTS.halted (initial b))) ∧
    (Loop.date false (run x) 74=1332 ↔
      ¬Halts CTS.next CTS.halted (initial a) ∧ ¬Halts CTS.next CTS.halted (initial b)) := by
  rw [(unedited h).1,(unedited h).2.1,(unedited h).2.2,exhausts,exhausts]
  cases a <;> cases b <;> decide

theorem causal (a b : Bool) :
    let x := row a b
    run x 74 83=a ∧ run x 74 255=b ∧
    run x 1335 2=(a == b) ∧
    ∀c d,trial x c d 1335 2=(c == d) ∧
      decode (fun t => trial x c d t 2)=(c,d) := by
  have h := ready a b
  exact ⟨(heads h).1,(heads h).2, (unedited h).2.1,
    fun c d => ⟨(heard h c d).2,recover h c d⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
