import Rule30.FlareTrackNinePlate

/-! The fixed site-two clock with unboundedly late captures and a literal blocking switch. Only the first zero slot can matter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nine
open HiddenTile.Ivy.Fifo (Word)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false
variable {x : Row} {a b : Bool} {w e : Word} {j i n d r k : Nat}

theorem ready (b : Bool) (d : Nat) (e : Word) : Armed (row b d e) (site 0) := by
  have q : ∀z : Int,z<13 → row b d e z=bit (38+z) :=
    fun z u => room d e b z (by unfold lane;omega) (by omega)
  rw [show site 0=9 by decide]
  refine ⟨fun i hi => ?_,?_⟩
  · rw [q i (by omega),show 47+(i-9)=38+i by omega]
  open Center.Reverse in
    simp only [Center.Reverse.word,q _ (show (9:Int)<13 by decide),
      q _ (show (9:Int)+1<13 by decide),q _ (show (9:Int)+1+1<13 by decide),
      q _ (show (9:Int)+1+1+1<13 by decide)]
    decide

theorem intact (v : 0<d) (e : Word) :
    Column.Heartbeat.intact (row true d e) := by
  have q := protect v e
  rw [Column.Heartbeat.exact_clock (ready ..)]
  exact q.1.silent q.2

theorem spatial (h : starts e i) :
    first (row false d e) (304+286*(d+i)) := by
  have g := armed (d:=d) h
  unfold pulse board at g
  have z := Wave.signal g (by omega)
  rw [show flightTime (11*(d+i+1))-0=304+286*(d+i) by unfold flightTime;omega] at z
  exact z

theorem trigger (h : starts e i) :
    Column.initialPair (row false d e) (302+286*(d+i)) ∧
    Column.Heartbeat.breaks (row false d e) (303+286*(d+i)) := by
  have a := ready false d e
  have u := spatial (d:=d) h
  exact ⟨(Column.time a).mpr (by rwa [show 302+286*(d+i)+2=304+286*(d+i) by omega]),
    Column.Heartbeat.missing a (by rwa [show 303+286*(d+i)+1=304+286*(d+i) by omega])⟩

theorem detects (h : starts e i) (v : 0<d) :
    Column.detects (row b d e) ↔ b=false := by
  rw [Column.equivalence (ready ..)]
  cases b
  · exact iff_of_true (spatial h).rings rfl
  have q := protect v e
  exact iff_of_false (q.1.silent q.2) (by decide)

theorem pins (h : starts e i) (v : 0<d) (q : b=true ∨ j≤d+i) :
    (aPin (row b d e) j=true ↔ b=false ∧ j=d+i) ∧
    (bPin (row b d e) j=true ↔ b=false ∧ j=d+i) ∧
    (cPin (row b d e) j=true ↔ b=false ∧ j=d+i) := by
  cases b
  · by_cases u : j<d+i
    · obtain ⟨r,g,f⟩ := waiting (armed h) u
      simp [r,g,f,show j≠d+i by omega]
    have e' : j=d+i := by simp at q;omega
    subst j
    obtain ⟨r,g,f⟩ := arrival (armed (d:=d) h)
    simp [r,g,f]
  obtain ⟨r,g,f⟩ := blocked (protect v e) j
  simp [r,g,f]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nine
