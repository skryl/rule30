import Rule30.HiddenTileElmBoard

/-! Two fixed tests of the same installation. At every tick look
for 00100 at sites zero to four, or compare the current bit at
site zero with its predecessor 101 ticks earlier. -/
namespace Rule30.HiddenTile.Elm
open Ash (period)
open Oak (Menu Strike state)
open Rotor.Front.Pair.Compass (bit)

def reports (r : Nat → Row) (b : Bool) :=
  (alarm r ↔ b=true) ∧ ((∃t,detector.fires (r t)) ↔ b=true) ∧
    (b=false → ∀ t,∀ i : Fin 5,r t i.val=bit (10*↑t+↑i.val))

variable {n k i d j : Nat} {m : Menu} {s b : Bool} {r : Nat → Row}

theorem Station.reports (g : Station r (finish n) b) :
    Elm.reports (look r (finish n)) b :=
  ⟨g.breaks (by unfold finish;omega),g.detect,fun h => (h ▸ g : Station r (finish n) false).cold⟩

theorem measured (m : Menu) (n : Nat) (s : Bool) :
    reports (run (board m n s)) (state m s (n+1)) := by
  obtain ⟨g,h⟩ := initial m n s
  rw [runBoard,←h]
  exact g.output.station.reports

theorem observed (m : Menu) (s : Bool) (l : i≤n) :
    Spruce.Window (rack (board m n s) n i) (state m s (i+1)) ∧
    (occupied (board m n s) n i ↔ state m s (i+1)=true) := by
  obtain ⟨g,h⟩ := initial m n s
  have a := g.window l
  rw [h] at a
  rw [occupied,rack,original]
  exact ⟨a,(Cedar.transcript a 0).2.2.2.2.2⟩

theorem result (m : Menu) (n : Nat) (s : Bool) :
    (detector.eventually (board m n s) ↔ occupied (board m n s) n n) ∧
    (alarm (run (board m n s)) ↔ occupied (board m n s) n n) := by
  have z := measured m n s
  rw [(observed m s (Nat.le_refl n)).2]
  exact ⟨z.2.1,z.1⟩

theorem physical (m : Menu) (n i : Nat) (s : Bool) :
    let x := board m n s
    rack x n i 29=run x (period*i+8642) (↑(center n)-7958) ∧
    Cedar.result (rack x n i)=run x (period*i+8740) (↑(center n)-7865) := by
  have z := Oak.positions (Fir.view (board m n s) (center n)) i
  rw [Fir.view_run,Fir.view_run,Fir.view,Fir.view] at z
  exact z

theorem modified (l : k≤n) (h : occupied (board m n s) n k) (c : Strike d j) :
    reports (veto (board m n s) n k d j) (Oak.updated m s k (n+1)) := by
  obtain ⟨g,e⟩ := initial m n s
  rw [occupied,rack,original] at h
  have q := (g.veto l h c).reports
  rwa [e,←editBoard] at q

theorem seen (m : Menu) (n : Nat) (s : Bool) (h : state m s (n+1)=true) :
    detector.fires (run (board m n s) (date (finish n))) ∧
    run (board m n s) (date (finish n)) 0≠bit (10*↑(date (finish n))) := by
  obtain ⟨g,e⟩ := initial m n s
  have q := g.output.station
  rw [e,h] at q
  rw [runBoard]
  exact q.present

end Rule30.HiddenTile.Elm
