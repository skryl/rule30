import Rule30.BobbinStationArrayRun

/-!
Repeat the complete physical calculation on a single orbit. Each
copy has a new location. One fixed detector observes just the chosen
crossing. The approach and all later ticks are covered.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank
open Flight (Blank span site)
open Home (Local sameAlarm)
set_option Elab.async false
set_option maxHeartbeats 1200000

def depth (s : List Bool) := 96+time s
def input (m n : Nat) (s : List Bool) (p q : Bool) :=
  Flight.launch (row s p q) 62 (span m n)
def copy (m n k : Nat) (s : List Bool) (p q : Bool) (t : Nat) : Row :=
  fun i => run (input m n s p q) (span m k+t) (site m n k i)

variable (m n k : Nat) (s u v : List Bool) (p q d : Bool)

theorem installed :
    HiddenTile.Restart.Past (input m n s p q)
      (-4*↑(time s+272)-4*↑(span m n)) ∧
    Blank (input m n s p q) (62-↑(span m n)) := by
  have g := background (initial s p q).1
  rw [size] at g
  exact ⟨Flight.quiet g (by omega) _,Flight.clear _ _ _⟩

theorem seen (bound : depth s≤m) (t : Nat) (i : Int)
    (lo : -33-↑(time s)+↑t≤i) :
    copy m n k s p q t i=run (row s p q) t i := by
  unfold depth at bound
  exact Flight.replay (blank s p q) _ _ _ _ _ (by omega)

/-- Within the entire cone of the decision the initial state is a
literal displacement of the station program, independent of N. -/
theorem direct (bound : depth s≤m) (i : Int) (lo : -33-↑(time s)≤i) :
    input m n s p q (i-↑(span m n))=row s p q i := by
  have h := seen m n 0 s p q bound 0 i (by omega)
  simpa [copy,site,span,run] using h

theorem pair (bound : depth s≤m) :
    let x := input m n s p q
    x (7-↑(span m n))=p ∧ x (8-↑(span m n))=q ∧
    ∀ r b (i : Int), -33-↑(time s)-↑(span m n)≤i →
      i≠7-↑(span m n) → i≠8-↑(span m n) → x i=input m n s r b i := by
  have h := direct m n s p q bound
  obtain ⟨a,b,g⟩ := Home.start p q
  dsimp only
  refine ⟨(h _ (by omega)).trans ((edge s p q _ (by decide)).trans a),
    (h _ (by omega)).trans ((edge s p q _ (by decide)).trans b),?_⟩
  intro r c i lo h1 h2
  rw [show i=i+↑(span m n)-↑(span m n) by omega,h _ (by omega),
    direct m n s r c bound _ (by omega)]
  by_cases l : -33≤i+↑(span m n)
  · rw [edge _ _ _ _ l,edge _ r c _ l]
    exact g r c _ (by omega) (by omega)
  simp only [row,if_pos (by omega : i+↑(span m n)≤0)]

theorem approach (bound : depth s≤m) (t : Nat) (le : t<span m n) :
    ¬Pair.detector.fires (run (input m n s p q) t) := by
  have a : Local (input m n s p q) (Home.startRow m n p q) (-33-↑(span m n)) 0 := by
    intro i lo
    rw [Int.add_zero,show i=i+↑(span m n)-↑(span m n) by omega,
      direct m n s p q bound _ (by omega),edge _ _ _ _ (by omega)]
    have z := Flight.replay (Home.blank p q) m n 0 0 (i+↑(span m n))
      (by unfold depth at bound;omega)
    simpa [Home.startRow,site,span,run] using z.symm
  have e : Pair.detector.fires (run (input m n s p q) t) ↔
      Pair.detector.fires (run (Home.startRow m n p q) t) := by
    apply sameAlarm
    intro i lo _
    simpa only [Int.add_zero] using a.next t i (by omega)
  rw [e,Home.approaching]
  omega

theorem stationary (bound : depth s≤m) (t : Nat) :
    Pair.detector.fires (run (input m n s p q) t) ↔
      t=span m n+time s ∧ value s p q=false := by
  by_cases lt : t<span m n
  · exact iff_of_false (approach m n s p q bound t lt) (by omega)
  rw [show t=span m n+(t-span m n) by omega,run_add,input,
    Flight.arrival (blank _ _ _),ordinary]
  exact and_congr (by omega) Iff.rfl

theorem cone {x : Row} (bound : depth s≤m)
    (h : ∀ i : Int, -33-↑(time s)-↑(span m n)≤i → x i=input m n s p q i)
    (t : Nat) (le : t≤span m n+time s) :
    Pair.detector.fires (run x t) ↔ t=span m n+time s ∧ value s p q=false := by
  have z : Local x (input m n s p q) (-33-↑(time s)-↑(span m n)) 0 := by
    intro i hi
    rw [Int.add_zero,h _ hi]
  rw [←stationary m n s p q bound t]
  apply sameAlarm
  intro i lo _
  simpa only [Int.add_zero] using z.next t i (by omega)

theorem measured (bound : depth (u++d::v)≤m) :
    let f := copy m n k (u++d::v) p q
    f (time u) (-29)=d ∧ f (issued u) 1=value (u++[d]) p q := by
  obtain ⟨a,b,_⟩ := reads u v p q d
  have eq := duration u v d
  unfold issued at eq
  exact ⟨(seen m n k _ p q bound _ _ (by omega)).trans a,
    (seen m n k _ p q bound _ _ (by unfold issued;omega)).trans b⟩

theorem terminal (bound : depth s≤m) :
    let f := copy m n k s p q
    f (time s) 6=(!value s p q) ∧
    (Pair.detector.fires (f (time s)) ↔ value s p q=false) := by
  have h := seen m n k s p q bound (time s)
  refine ⟨(h _ (by omega)).trans (done s p q).data,?_⟩
  have e := sameAlarm (fun i lo _ => h i (by omega))
  rw [e,ordinary]
  simp

end Rule30.Quad.Command.BobbinStation.Bank
