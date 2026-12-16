import Rule30.FlareBeamShield

/-! A stationary detector. The direct contact decides the site-2 report when an already armed receiver is still quiet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

def pos (n : Nat) := site n-1

theorem high (h : Quiet.Beam x t (pos n) true r) (z : 2≤r) (w : Cover x t (pos n)) :
    first (run x t) (16+26*n) := by
  have g := sends h z w
  rw [pos,Int.sub_add_cancel] at g
  have f := g.signal (by unfold flightTime;omega)
  rw [show flightTime n-2=16+26*n by unfold flightTime;omega] at f
  exact f

theorem low (h : Quiet.Beam x t (pos n) false r) (z : 5≤r) (w : Cover x t (pos n)) :
    ¬rings (run x t) := by
  rintro ⟨u,g⟩
  exact ((waits h z w).keep (by decide) u).1.quiet
    (by unfold pos site;omega) (by unfold pos site;omega) g

def waiting (x : Row) (t : Nat) := ∀s<t,¬lit (run x s)

theorem signal (h : Quiet.Beam x t (pos n) true r) (z : 2≤r) (w : Cover x t (pos n))
    (g : Armed x (site m)) (l : waiting x t) :
    Column.initialPair x (t+14+26*n) ∧
    Column.Heartbeat.breaks x (t+15+26*n) := by
  have v := (high h z w).shift l
  refine ⟨(Column.time g).mpr ?_,Column.Heartbeat.missing g ?_⟩
  · rwa [show t+14+26*n+2=t+(16+26*n) by omega]
  rwa [show t+15+26*n+1=t+(16+26*n) by omega]

theorem intact (h : Quiet.Beam x t (pos n) false r) (z : 5≤r) (w : Cover x t (pos n))
    (g : Armed x (site m)) (l : waiting x t) :
    Column.Heartbeat.intact x := by
  rw [Column.Heartbeat.exact_clock g]
  rintro ⟨s,v⟩
  by_cases k : s<t
  · exact l s k v
  apply low h z w
  exact ⟨s-t,by rw [←run_add,show t+(s-t)=s by omega];exact v⟩

theorem detects (h : Quiet.Beam x t (pos n) b r) (z : 5≤r) (w : Cover x t (pos n))
    (g : Armed x (site m)) (l : waiting x t) :
    Column.detects x ↔ b=true := by
  rw [Column.equivalence g]
  cases b
  · exact iff_of_false ((Column.Heartbeat.exact_clock g).mp (intact h z w g l)) (by decide)
  exact iff_of_true ((high h (by omega) w).shift l).rings rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
