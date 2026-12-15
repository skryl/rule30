import Rule30.WatchHeadShadow

/-! The reference seed has two fixed exteriors. When installed
below an actual fork, its lower projection holds for the entire
countdown regardless of the incoming pulse payload. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

variable {x y : Row} {j : Int} {t p : Nat}

theorem agree_step (h : Below x y j) (a : Rail x j p) (b : Rail y j p) :
    Below (frame x 1) (frame y 1) j := by
  have k : x j=y j := a.1.trans b.1.symm
  have r := h.next k
  intro i l
  rw [HeadGauge.tick,HeadGauge.tick,h i l]
  by_cases u : i=j-1
  · rw [u,show j-1+1=j by omega,show j-1+2=j+1 by omega]
    simp only [localRule,a.2,b.2]
  rw [r _ (by omega),r _ (by omega)]

namespace Receiver

variable (e : Receiver)

def launch := 1+duration e.stages
def span := HeadFork.span e.stages
def exit := e.j-4-↑e.span
def pad := (15-(e.jobs.length+3*e.launch)%15)%15
def width := 4+e.span+962*e.jobs.length+233*(e.launch+e.pad)
def first := output false e.stages

theorem arrives : Live (frame e.seed e.launch) e.exit e.first (load e.jobs blank) := by
  rw [launch,add]
  exact e.start.after e.good

theorem leftDeck : Deck e.seed (e.j-↑e.width) 8 blank := by
  have r := skip (rewind (plain e.arrives.2)) e.pad
  rw [show e.j-↑e.width=e.exit-962*↑e.jobs.length-233*↑e.launch-233*↑e.pad by
    unfold width exit;omega]
  apply r.phase
  unfold pad
  omega

theorem left (i : Int) (l : i<e.j-↑e.width) :
    e.seed i=outside.read (e.j-↑e.width-i-1).toNat := by
  have k := deckRead e.leftDeck (e.j-↑e.width-i-1).toNat
  rw [show e.j-↑e.width-1-↑(e.j-↑e.width-i-1).toNat=i by omega] at k
  rw [k,←edge [],show HeadChip.width []=0 by decide,Nat.zero_add]
  rfl

theorem follow (h : Below x (gate e.j e.next) e.j)
    (r : Quiet x e.j 8 t) : Below (frame x t) (frame e.seed t) e.j := by
  induction t with
  | zero =>
    rw [origin,origin]
    exact fun i l => (h i l).trans (e.installed i l).symm
  | succ t ih =>
    rw [add,add]
    exact agree_step (ih (fun k l => r k (by omega))) (r _ (by omega)) (e.rail t)

end Receiver

def after (a : Stage) (j : Int) (as : Script) (us : Program) (g : HeadFork.valid false as) :
    Receiver := ⟨a.start j,as,us,g⟩

theorem shadow {a : Stage} {as : Script} {us : Program} {q : Bool}
    (h : Running x j q (a::as) us) (ok : a.valid q) (g : HeadFork.valid false as)
    (l : t≤15*a.due q) :
    Below (frame x (a.time+t)) (frame (after a j as us g).seed t) (a.start j) := by
  rw [add]
  exact (after a j as us g).follow (setup h.entry ok)
    (fun r d => (boundary h.entry ok).2.wait r (by omega))

end Rule30.HeadShadow
