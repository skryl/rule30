import Rule30.PentaSpliceBellRun

/-! A stationary witness for the actual edited movie. Interventions
cannot reach the detector before the opening. After the opening the
ordinary Flare proof applies to the exact final row. -/
namespace Rule30.Penta.Splice.Bell
open Rule30.Two.Feedback.Five (Held)
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (adjust intervene Film Free restarted)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
set_option Elab.async false
variable {x : Row} {k n t : Nat} {d : Bool} {u : Program}

theorem distant (l : k<n) : 2+↑(delay n)<wire n k := by
  have q := (Pin.ready (delay n)).1
  unfold wire center base port
  unfold delay at *
  omega

theorem remoteAt (i : Int) (b : i≤2) (x : Row) (f : Schedule) (l : k≤n) (t : Nat) (e : t≤delay n) :
    history x n f k t i=run x t i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←ih (by omega),history,intervene]
    split
    · rfl
    next z =>
      let A := history x n f k
      have a : A t=run (A (date k)) (t-date k) := by
        have o : A (date k)=run (A (65*k)) 13 := settled x n f k 13
        rw [o,←run_add,←settled x n f k,
          show 65*k+(13+(t-date k))=t by unfold date at *;omega]
      change run (adjust (A (date k)) 0 (wire n k) (f k)) (t-date k) i=A t i
      rw [a,adjust]
      split
      · have h := distant (k:=k) (n:=n) (by omega)
        rw [Tidepool.clear _ _ _ (by omega),Nat.zero_add]
      rfl

theorem represent (x : Row) (n : Nat) (f : Schedule) (k : Nat) :
    ∃w : Row,∀v,65*k≤v → history x n f k v=run w v := by
  induction k with
  | zero => exact ⟨x,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨if f k then Pin.Passage.witness w (date k) (wire n k) else w,?_⟩
    intro v l
    have q : date k≤v := by unfold date;omega
    rw [history,intervene,if_neg (by omega),h _ (by unfold date;omega),adjust]
    split
    · change run (veto w (date k) (wire n k)) (v-date k) =
        run (Pin.Passage.witness w (date k) (wire n k)) v
      rw [←Pin.Passage.splice,←run_add,Nat.add_sub_of_le q]
    rw [run,←run_add,Nat.add_sub_of_le q]

theorem receive (f : Schedule) (h : Ready x u d) :
    let n := u.length
    let A := history x n f n
    Pin.Port (A (delay n)) (port n) ∧
    A (delay n) (port n)=stateAt (tune f u) d ∧
    Pin.Passage.Verdict (fun v => A v 2) (stateAt (tune f u) d) (due n) := by
  let n := u.length
  obtain ⟨w,e⟩ := represent x n f n
  have z := terminal f h
  rw [current,e _ (by omega)] at z
  obtain ⟨q,g⟩ := finish z
  have r : 65*n≤delay n := by unfold delay;omega
  dsimp only
  rw [e _ r]
  refine ⟨q,g,?_⟩
  have equiv : (fun v => history x n f n v 2)=(fun v => run w v 2) := by
    funext v
    by_cases l : 65*n≤v
    · rw [e v l]
    rw [remoteAt 2 (by decide) x f (Nat.le_refl n) v (by omega),
      (Pin.ready _).exterior (send h).1 (by omega : v≤delay n) _ (by decide),
      (Pin.ready _).exterior q (by omega : v≤delay n) _ (by decide)]
  rw [equiv,←g]
  exact Pin.Passage.record q (Pin.ready _)

/-- The same temporal witness also agrees on the four sites of
the spatial Flare detector, including their entire prehistory. -/
theorem panel (f : Schedule) (h : Ready x u d) :
    let n := u.length
    let A := history x n f n
    (∃t,lit (A t)) ↔ stateAt (tune f u) d=true := by
  let n := u.length
  obtain ⟨w,e⟩ := represent x n f n
  have z := terminal f h
  rw [current,e _ (by omega)] at z
  obtain ⟨q,g⟩ := finish z
  have eq (v : Nat) (i : Int) (l : i≤2) :
      history x n f n v i=run w v i := by
    by_cases a : 65*n≤v
    · rw [e v a]
    rw [remoteAt i l x f (Nat.le_refl n) v (by unfold delay;omega),
      (Pin.ready _).exterior (send h).1 (by unfold delay;omega : v≤delay n) i (by omega),
      (Pin.ready _).exterior q (by unfold delay;omega : v≤delay n) i (by omega)]
  have p : (∃t,lit (history x n f n t)) ↔ rings w := by
    apply exists_congr
    intro t
    rw [lit,lit,eq t (-2) (by decide),eq t (-1) (by decide),eq t 0 (by decide),
      eq t 1 (by decide)]
  dsimp only
  rw [p,←Column.equivalence ((Pin.ready _).ready q),Pin.alarm (Pin.ready _) q]
  unfold port at g
  rw [g]

end Rule30.Penta.Splice.Bell
