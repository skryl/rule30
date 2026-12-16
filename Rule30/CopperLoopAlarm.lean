import Rule30.CopperLoopPast

/-! Exact response for arbitrary tap rank and an admissible contact
time. A contact-time veto only concerns a diagnostic copy. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)

variable (q : Setup) (b : Bool)

def report := date q+72

theorem ringing : detector.fires (run (start q false) (report q)) ∧
    ∀ t<report q, ¬detector.fires (run (start q false) t) := by
  obtain ⟨a,s⟩ := send q.k
  constructor
  · apply tested.mpr
    intro i lo hi
    rw [report,launched q false _ _ (by omega),captured s i lo hi]
  intro t l m
  have z := tested.mp m
  by_cases h : t≤date q
  · exact before q false t h z
  have r := z.now
  unfold report at l
  rw [show t=date q+(t-date q) by omega,hit,launched q false _ _ (by omega),
    launched q false _ _ (by omega)] at r
  exact (a.1 _ (by omega)).2 r

theorem forever (t : Nat) : ¬detector.fires (run (start q true) t) := by
  intro m
  have z := tested.mp m
  by_cases h : t≤date q
  · exact before q true t h z
  have r := z.now
  rw [show t=date q+(t-date q) by omega,run_add,idle,restored] at r
  exact quiet q.k 0 _ r

theorem response : detector.eventually (start q b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(ringing q).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => forever q t h) (by decide)

theorem vetoed (u : Nat) (l : u≤268) :
    ¬detector.fires (run (edited (run (start q false) (date q))) u) := by
  intro m
  have a (i : Int) (hi : 0≤i) :
      run (edited (run (start q false) (date q))) u i=run (edited (plate q.k false)) u i := by
    apply light_cone
    intro j p _
    rw [edited,edited,atRank q false j (by omega)]
  have r := (tested.mp m).now
  rw [hit,a _ (by decide),a _ (by decide)] at r
  exact suppress q.k 0 _ r

theorem raw (e : Nat) :
    (clock q b e).tap (rank q.k)+↑(date q)=31 ∧
    (clock q b e).row (date q) ((clock q b e).tap (rank q.k))=b := by
  rw [tap,Clock.row,show (clock q b e).P=1 from rfl,Nat.one_mul,frame,ray,Int.sub_add_cancel]
  exact ⟨rfl,reading q b⟩

theorem raw3 (e t : Nat) (h : 3*t=date q) :
    (clock3 q b e).tap (rank q.k)+↑(date q)=31 ∧
    (clock3 q b e).row t ((clock3 q b e).tap (rank q.k))=b := by
  rw [tap3,Clock.row,show (clock3 q b e).P=3 from rfl,h,frame,ray,Int.sub_add_cancel]
  exact ⟨rfl,reading q b⟩

end Rule30.Copper.Loop
