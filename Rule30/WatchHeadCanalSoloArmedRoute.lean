import Rule30.WatchHeadCanalSoloArmedChoices

/-! The three requests converge to a west entrance after
six or seven more trials, independent of later data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

variable {x : Row} {j : Int}

theorem endThree (h : Prefix x j 17 0xdf2a) : Prefix (run x 33) (j+3) 4 4 := by
  have a := h.forced (show Check 17 0xdf2a 12 [0x6aa] by decide +kernel)
  have b := a.forced (show Check 12 0x6aa 11 [0x78a] by decide +kernel)
  have c := b.forced (show Check 11 0x78a 4 [4] by decide +kernel)
  rw [←run_add,←run_add,show j+1+1+1=j+3 by omega] at c
  exact c

theorem middle (h : Prefix x j 28 0x3dc7f2a ∨ Prefix x j 27 0x79c7f2a ∨
    Prefix x j 26 0x1dc7f2a) : Prefix (run x 55) (j+5) 4 4 := by
  have p : Prefix (run (run x 11) 11) (j+1+1) 17 0xdf2a := by
    rcases h with a|b|c
    · have u := a.forced (show Check 28 0x3dc7f2a 23 [0x347f2a] by decide +kernel)
      exact u.forced (by decide +kernel)
    · have u := b.forced (show Check 27 0x79c7f2a 22 [0x87f2a] by decide +kernel)
      exact u.forced (by decide +kernel)
    have u := c.forced (show Check 26 0x1dc7f2a 23 [0x347f2a] by decide +kernel)
    exact u.forced (by decide +kernel)
  have d := endThree p
  rw [←run_add,←run_add,show j+1+1+3=j+5 by omega] at d
  exact d

theorem split (h : Prefix x j 32 F) :
    Prefix (run x 11) (j+1) 27 0x79c7f2a ∨
    Prefix (run (run x 11) 11) (j+1+1) 26 0x1dc7f2a := by
  obtain ⟨v,e,g⟩ := h.next (show Check 32 F 30 [0x2f9c7f2a,0x3f9c7f2a,0x229c7f2a] by
    decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact .inl (g.shorten (by decide) (by decide))
  · exact .inl (g.shorten (by decide) (by decide))
  exact .inr (g.forced (by decide +kernel))

theorem Launch.exit (h : Launch x j) :
    Prefix (run x 66) (j+6) 4 4 ∨ Prefix (run x 77) (j+7) 4 4 := by
  have p : (Prefix (run x 11) (j+1) 28 0x3dc7f2a ∨ Prefix (run x 11) (j+1) 27 0x79c7f2a) ∨
      Prefix (run (run x 11) 11) (j+1+1) 26 0x1dc7f2a := by
    rcases h with a|b|c
    · exact .inl (.inl (a.forced (by decide +kernel)))
    · exact .inl (.inr (b.forced (by decide +kernel)))
    exact (split c).imp_left Or.inr
  rcases p with (a|b)|c
  · have g := middle (.inl a)
    rw [←run_add,show j+1+5=j+6 by omega] at g;exact .inl g
  · have g := middle (.inr (.inl b))
    rw [←run_add,show j+1+5=j+6 by omega] at g;exact .inl g
  have g := middle (.inr (.inr c))
  rw [←run_add,←run_add,show j+1+1+5=j+7 by omega] at g;exact .inr g

theorem Launch.send (h : Launch x j) :
    Present (run x 131) (j-13) false ∨ Present (run x 142) (j-12) false := by
  rcases h.exit with f|f
  · have d := Steer.west_entry f.west f.packet
    rw [←run_add,show j+6-19=j-13 by omega] at d;exact .inl d
  have d := Steer.west_entry f.west f.packet
  rw [←run_add,show j+7-19=j-12 by omega] at d;exact .inr d

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
