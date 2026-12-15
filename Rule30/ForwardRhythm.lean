import Rule30.ForwardRhythmMeeting

/-!
Two permanent sensor pairs and four origin walkers. The only
unbounded observer data are positions. Empty can be recognized
either by current sensor coincidence at a contact, or by two
unchanged literal comparisons without any coincidence test.
A signal produced by Rule 30 alone remains open.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (code data)
open CTS (Program next halted)
open Pulse (Word)
open ForwardLocal (serial table)
open ForwardTandem (loaded)

def alarm (count d : Nat) (x : Row) (k : Kind) :=
  ∃ s, Start d x s ∧ Reports d (serial count d x) k s

theorem correct (p : Program) (w : Word) (k : Kind) :
    Halts next (want k) (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) k := by
  obtain ⟨s,m,h⟩ := boot p w
  rw [alarm,table,loaded]
  constructor
  · exact fun g => ⟨s,m,complete h g⟩
  rintro ⟨_,i,j⟩
  obtain rfl := m.unique i
  exact sound h j

theorem ordinary (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) .echo :=
  correct p w .echo

theorem touch (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) .touch :=
  correct p w .touch

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (CTS.initial p.prog w) ↔
      alarm p.prog.size (data p.prog).length ((code p.prog).row w) (.mark p.mark.val) := by
  rw [←correct]
  simp [Halts,want,Plan.Target.marked,Fin.ext_iff]

end Rule30.ForwardRhythm
