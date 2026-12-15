import Rule30.HiddenTileSpruceScopeTail

/-! The 16-tick word survives all four veto tests exactly as
the complete parse does. Its final 15 ticks suffice for ordinary
inputs, yet are fooled by the edit of the generated head itself. -/
namespace Rule30.HiddenTile.Spruce.Scope

theorem two (b : Bool) (t : Nat) :
    (across (run (load b) t) ↔ detector.fires (run (load b) t)) ∧
    (vertical (run (load b)) t ↔ detector.fires (run (load b) t)) := by
  rw [alarm]
  exact ⟨(normal b t).1,(normal b t).2.1⟩

theorem three (b : Bool) (t : Nat) :
    suffix (run (load b)) t ↔ detector.fires (run (load b) t) := by
  rw [alarm]
  simpa using (normal b t).2.2

theorem source_hit (b : Bool) :
    (∃ t,vertical (run (load b)) t) ↔ Halts CTS.next target.marked (CTS.initial program [b]) := by
  rw [←detectsSecond]
  exact exists_congr fun t => (two b t).2

theorem vetoes (t : Nat) :
    agrees (edit (load true) 6 72) false (6=6255) t ∧
    agrees (edit (load true) 790 849) false (790=6255) t ∧
    agrees (edit (load true) 6157 (-1149)) false (6157=6255) t ∧
    agrees (edit (load true) 6255 (-1056)) false (6255=6255) t :=
  ⟨edited (j:=12066) initialEdits.1 (by decide) (by decide) (by decide) edit1 t,
    edited (j:=12059) initialEdits.2 (by decide) (by decide) (by decide) edit2 t,
    edited (j:=4694) lateEdits.1 (by decide) (by decide) (by decide) edit3 t,
    edited (j:=4689) lateEdits.2 (by decide) (by decide) (by decide) edit4 t⟩

def lastEdit := edit (load true) 6255 (-1056)

theorem alias_event (t : Nat) :
    (suffix lastEdit t ↔ t=6888) ∧ ¬vertical lastEdit t ∧ ¬across (lastEdit t) := by
  have a := (vetoes t).2.2.2
  simp [agrees] at a
  exact ⟨a.2.2,a.2.1,a.1⟩

theorem truncate {x y n : Nat} (l : n≤15) (a : x%32768=0x6a09) (b : y%32768=0x6a09) :
    x%2^n=y%2^n := by
  have c : 2^n ∣ (32768 : Nat) := Nat.pow_dvd_pow 2 l
  rw [←Nat.mod_mod_of_dvd x c,a,←b,Nat.mod_mod_of_dvd _ c]

theorem same_suffix (n : Nat) (l : n≤15) :
    history (run (load true)) (6255+1) % 2^n=history lastEdit (6888+1) % 2^n := by
  have a := (normal true 6255).2.2.mpr (Or.inl ⟨rfl,rfl⟩)
  have b := (alias_event 6888).1.mpr rfl
  exact truncate (x:=history (run (load true)) (6255+1)) (y:=history lastEdit (6888+1)) l a b

end Rule30.HiddenTile.Spruce.Scope
