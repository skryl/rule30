import Rule30.PentaDifferenceRoute

/-! Every ordinary tick is monitored at fixed sites. A first
difference at i means first alarm at exactly 5202+6630*i, even
when more differences lie beyond it. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
open HiddenTile.Balance (blanks plain detector firstAt)
set_option Elab.async false
variable {s : Stream} {i t : Nat}

theorem either (s : Stream) : Quiet s ∨ ∃ i, First s i := by
  have h (n : Nat) (e : diff (s n)=true) : ∃ i,First s i := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases d : ∃ j<n,diff (s j)=true
      · obtain ⟨j,b,w⟩ := d
        exact ih j b w
      exact ⟨n,e,fun j l => by cases a : diff (s j);rfl;exact False.elim (d ⟨j,l,a⟩)⟩
  by_cases a : ∃ j,diff (s j)=true
  · obtain ⟨j,d⟩ := a
    exact Or.inr (h _ d)
  exact Or.inl (fun j => by cases e : diff (s j);rfl;exact False.elim (a ⟨j,e⟩))

theorem First.entry (e : First s i) :
    Hot (Ruler.frame (row s) (arrival i)) (-12-↑(arrival i)) [middle] := by
  have g : Hot (Ruler.frame (row s) (delay i)) 90 (blanks (turns i)++[middle]) :=
    e.travel _
  have f := g.travel
  have d := schedule i
  rw [←Ruler.add,(plain _).2.1,d.1,(plain _).1,
    show (90:Int)-↑(78*turns i)= -12-↑(arrival i) by omega] at f
  exact f

theorem First.hit (e : First s i) : detector.fires (run (row s) (arrival i)) := by
  rw [Balance.fires];exact e.entry.word

theorem First.none (e : First s i) (a : t<arrival i) : ¬detector.fires (run (row s) t) := by
  rw [Balance.fires]
  by_cases z : t<delay i
  · exact (e.early z (t+1)).clear _ (by rw [spanTrack];omega) (by omega)
  have d := schedule i
  have g : Hot (Ruler.frame (row s) (delay i)) 90 (blanks (turns i)++[middle]) :=
    e.travel _
  have f := Balance.noMid g (t:=t-delay i) (by omega)
  rwa [←Ruler.add,show delay i+(t-delay i)=t by omega,
    show (90:Int)-10*↑(turns i)-↑(t-delay i)= -12-↑t by omega] at f

theorem First.alarm (e : First s i) : firstAt (row s) (arrival i) :=
  ⟨e.hit,fun _ h => Nat.le_of_not_lt (fun u => e.none u h)⟩

theorem firstAlarm (s : Stream) (t : Nat) :
    firstAt (row s) t ↔ ∃ i, First s i ∧ t=arrival i := by
  constructor
  · intro g
    rcases either s with z|⟨i,a⟩
    · exact False.elim (quietRelease z t g.1)
    exact ⟨i,a,Nat.le_antisymm (g.2 _ a.hit) (a.alarm.2 _ g.1)⟩
  rintro ⟨i,a,rfl⟩
  exact a.alarm

theorem stream (s : Stream) : detector.eventually (row s) ↔ ¬ Quiet s := by
  constructor
  · rintro ⟨t,g⟩ e
    exact quietRelease e t g
  intro e
  obtain ⟨i,a⟩ := (either s).resolve_left e
  exact ⟨_,a.hit⟩

end Rule30.Penta.Slant.Difference
