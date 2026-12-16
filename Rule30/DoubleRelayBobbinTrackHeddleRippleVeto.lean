import Rule30.DoubleRelayBobbinTrackHeddleRipplePriority

/-! A late single-site edit discards one physical delivery. Every
earlier four-sample window remains non-reporting, even ones that
straddle the edit. The detector recovers with no second intervention. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

/-- The complete column after setting one site to zero on tick 11*n+8. -/
def drop (x : Row) (n t : Nat) :=
  if t<11*n+8 then sample x t else
  sample (put (run x (11*n+8)) false) (t-(11*n+8))

variable {x : Row} {n : Nat}

theorem suffix (x : Row) (n t : Nat) :
    drop x n (11*(n+1)+t)=sample (retry (visit x n)) t := by
  rw [drop,if_neg (by omega),show 11*(n+1)+t-(11*n+8)=3+t by omega,
    sample,sample,retry,visit,←run_add,run_add x (11*n) 8]

theorem unchanged (h : Guard x) (p : First x n) (d : run (visit x n) 2 17=true)
    (i : Nat) (l : i<11*n+14) : drop x n i=sample x i := by
  have a := h.through p.1
  by_cases k : i<11*n+8
  · rw [drop,if_pos k]
  by_cases m : i<11*(n+1)
  · have g := a.turn (y:=run (visit x n) 2) (z:=put (run (visit x n) 8) false)
      (fun _ _ => rfl) (by rw [←run_add];exact keep _ _)
    have e := g.tail (i-(11*n+8)) (by omega)
    have f := a.quiet (i-11*n) (by omega)
    rw [show 8+(i-(11*n+8))=i-11*n by omega] at e
    rw [sample,visit,←run_add,show 11*n+(i-11*n)=i by omega] at f
    rw [drop,if_neg k,run_add x (11*n) 8]
    exact e.trans f.symm
  let j := i-11*(n+1)
  have b : j<3 := by dsimp [j];omega
  have e := (a.retry d).quiet j (by omega)
  have f := (h.launch p).trace j
  rw [rising,if_pos (by omega)] at f
  rw [show i=11*(n+1)+j by dsimp [j];omega,suffix]
  rw [sample,visit,←run_add] at f
  exact e.trans f.symm

/-- The redelivery costs exactly eleven ticks, including an all-tick
test across the edited row. -/
theorem delayed (h : Guard x) (p : First x n) (d : run (visit x n) 2 17=true)
    (g : fired (retry (visit x n))=true) (t : Nat) :
    Hold.hit (drop x n) t ↔ 11*(n+4)≤t ∧ t%11=0 := by
  by_cases l : t<11*(n+1)
  · rw [Hold.hit,unchanged h p d _ (by omega),unchanged h p d _ (by omega),
      unchanged h p d _ (by omega),unchanged h p d _ (by omega)]
    change Hold.hit (sample x) t ↔ _
    rw [h.alarm p];omega
  let j := t-11*(n+1)
  have r := (h.through p.1).redelivery d g j
  have q : t=11*(n+1)+j := by dsimp [j];omega
  have a : Hold.hit (drop x n) t ↔ Hold.hit (sample (retry (visit x n))) j := by
    rw [q,Hold.hit,suffix,Nat.add_assoc,suffix,Nat.add_assoc,suffix,Nat.add_assoc,suffix]
    rfl
  rw [a,r];omega

open Priority (Data Live board)

theorem veto (east : Row) {v : Data} {j : Fin 4} (g : Live v j) (u : v j=false) (t : Nat) :
    let x := board east v
    let n := atTurn j
    run x (11*n+8) 17=true ∧
    (Hold.hit (sample x) t ↔ 11*(n+3)≤t ∧ t%11=0) ∧
    (Hold.hit (drop x n) t ↔ 11*(n+4)≤t ∧ t%11=0) := by
  obtain ⟨_,a,b⟩ := transported east g
  rw [u,Bool.not_false] at b
  have p : First (board east v) (atTurn j) := by
    refine ⟨live east g,?_⟩
    have y := (relay east g).1
    rw [u,Bool.not_false] at y
    exact y
  have d := (repeated east g u).2.2.2
  refine ⟨?_,(installed east v).alarm p t,delayed (installed east v) p a d t⟩
  rw [run_add];exact b

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
