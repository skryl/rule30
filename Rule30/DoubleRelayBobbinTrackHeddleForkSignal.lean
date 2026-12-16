import Rule30.DoubleRelayBobbinTrackHeddleForkTable

/-! A shared raw pair decodes the selected command. The register and
the exact four-sample detector on the unedited trajectory follow the
first equal input before a stop or the end of the three-command list. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

variable {x : Row} {q : Nat} {v : Data} {j : Fin 3} {b : Bool}

theorem interpret (h : Ready x) (p : Has x 2 177 q) (w : Window q b) :
    Guard x ∧ run x 2 17=true ∧ run x 8 17=b ∧ fired x=b := by
  obtain ⟨a,d⟩ := Ripple.pair h (q:=q) (fun i l => p i (by omega))
  have u := a.trans w.2.1
  have r := d.trans w.2.2
  refine ⟨Ripple.guarded h (q:=q) (fun i l => p i (by omega)) w.1,u,r,?_⟩
  rw [fired,u,r]
  rfl

/-- The first site distinguishes cancellation from continuing. The next
one distinguishes a release from both ways of continuing in low mode. -/
theorem controls (east : Row) (g : Live v j) :
    let y := enter east v j
    run y 8 31=allow (v j) ∧ run y 9 22= !(equal (v j)) := by
  obtain ⟨h,p⟩ := loaded east v j
  obtain ⟨a,b⟩ := observe h p
  exact ⟨a.trans (ports g).1,b.trans (ports g).2.1⟩

theorem signal (east : Row) (g : Live v j) :
    let z := visit (board east v) (turn j)
    Guard z ∧ run z 2 17=true ∧ run z 8 17=equal (v j) ∧ fired z=equal (v j) := by
  obtain ⟨h,p⟩ := loaded east v j
  rw [←observeAt]
  exact interpret (h.returning 1) (Link.advance h (n:=177) p) (ports g).2.2.1

theorem transfer (east : Row) (g : Live v j) :
    let z := visit (board east v) (turn j)
    run z 11 14=equal (v j) ∧ run z 33 2=equal (v j) := by
  obtain ⟨h,_,_,d⟩ := signal east g
  exact ⟨h.signal.trans d,h.transfer.trans d⟩

theorem silent (east : Row) (g : answer v=none) :
    Hold.Safe (visit (board east v) 252) false := by
  obtain ⟨h,p⟩ := Settle.launched 2806 (payload v) east
  exact fixed (h.returning 252) (Settle.throughRounds h p 252 34 (by decide)) (closed g)

theorem chosen (east : Row) (g : answer v=some j) :
    First (board east v) (turn j) := by
  obtain ⟨r,w⟩ := (selected v j).mp g
  obtain ⟨h,_,_,d⟩ := signal east r
  exact ⟨prior (initial east v) h,d.trans w⟩

/-- Only the ordinary single-site column is read. -/
theorem alarm (east : Row) (v : Data) (t : Nat) :
    Hold.hit (sample (board east v)) t ↔
      ∃ j,answer v=some j ∧ 11*(turn j+3)≤t ∧ t%11=0 := by
  have h := initial east v
  cases e : answer v with
  | none =>
    refine iff_of_false (h.permanent (locked h (silent east e)) t).2 ?_
    rintro ⟨j,q,_⟩
    contradiction
  | some j =>
    rw [h.alarm (chosen east e)]
    simp

theorem behavior (east : Row) (v : Data) :
    (∃t,Hold.hit (sample (board east v)) t) ↔
      ∃j, Live v j ∧ equal (v j)=true := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨j,a,_⟩ := (alarm east v t).mp p
    exact ⟨j,(selected v j).mp a⟩
  rintro ⟨j,p⟩
  exact ⟨_,(alarm east v (11*(turn j+3))).mpr
    ⟨j,(selected v j).mpr p,Nat.le_refl _,by omega⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
