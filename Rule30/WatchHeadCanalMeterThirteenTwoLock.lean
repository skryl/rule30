import Rule30.WatchHeadCanalMeterThirteenTwoPort

/-! On the original positive run, restoring just the generated
mark cell to high enters a permanent lock in two ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
open Packet

variable {x : Row} {p : Data}

private theorem exactField (a : Start x (true,true)) : Has (run x 8) 1 11 12 := by
  have e : ∀i : Fin 8,(0x5a:Nat).testBit i.val=ground 11 (7-i.val) := by decide +kernel
  have q : Has x (-7) 8 0x5a := by
    intro i l
    rw [show (-7:Int)+↑i=0-↑(7-i:Nat) by omega,a.1]
    exact e ⟨_,l⟩
  have g := (q.append (m:=19) a.2).after (m:=11) 8 (by decide)
  exact g.replace (by decide) (by decide +kernel)

private theorem close (a : Port x false) (w : Has x 1 11 44) : Off x 0 := by
  let s : Stage := ⟨5,12,[1]⟩
  let u : Stage := ⟨5,7,[3,35]⟩
  let v : Stage := ⟨5,24,[5,37,53]⟩
  have r : s.holds x 0 := ⟨1,by decide,w⟩
  obtain ⟨d,g,h⟩ := Stage.advance a.1 r (e:=u) (by decide)
  obtain ⟨l,m,k⟩ := Stage.advance g h (e:=v) (by decide)
  have t : trace x 0 6 2 := by
    refine ⟨?_,m⟩
    intro i b
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨a.1,d⟩
    exact ⟨g,l⟩
  obtain ⟨i,e,z⟩ := k
  have f : ∀j∈v.free,v.val j∈Canal.safe 8 := by decide
  exact t.off (Locked.forever ⟨m,_,f i e,z⟩)

theorem Start.port (a : Start x p) : Port (run x 8) (positive p) := by
  have h := (a.flow p p (by decide) (length p)).port
  rwa [a.genuine] at h

theorem Start.block (a : Start x p) (i : Nat) :
    ¬hit (run (trial (run x 8) 6 true) i) 0 := by
  cases h : positive p with
  | false =>
    have v := a.mark p p
    rw [a.genuine,Two.mark,h,Bool.not_eq_false'] at v
    have q : trial (run x 8) 6 true=run x 8 := by rw [←v,identity]
    rw [q,←run_add,←a.genuine]
    exact a.dark p p h _
  | true =>
    have v : p=(true,true) := by
      rcases p with ⟨b,c⟩
      cases b <;> cases c <;> first | rfl | contradiction
    subst p
    have r : Has (trial (run x 8) 6 true) 1 11 44 := by
      have e : ∀k : Fin 11,(44:Nat).testBit k.val=
          if k.val=5 then true else (12:Nat).testBit k.val := by decide
      intro k l
      simp only [trial,show (1:Int)+↑k=6 ↔ k=5 by omega,←exactField a k l]
      exact e ⟨_,l⟩
    exact close (a.port.set false) r 0 i

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
