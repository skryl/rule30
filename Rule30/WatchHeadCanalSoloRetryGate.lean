import Rule30.WatchHeadCanalSoloArmedResult

/-! A 35-cell active aperture. It can recur 22 ticks later on the
same physical orbit. The sampled high at its eastern edge is sufficient
for launch, even with the entire remaining eastern half-line free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)

def slot (v : Bool) := if v then 0x4ea9c7f2a else B
def Ready (x : Row) (j : Int) (v : Bool) := Prefix x j 35 (slot v)

variable {x : Row} {j : Int} {v : Bool}

theorem Ready.live (h : Ready x j v) : Armed.Live x j :=
  Or.inr (h.shorten (by decide) (by cases v <;> decide +kernel))

theorem Ready.cell (h : Ready x j v) : x (j+34)=v := by
  have f : (slot v).testBit 34=v := by cases v <;> decide +kernel
  exact (h.packet 34 (by decide)).symm.trans f

theorem Ready.launch (h : Ready x j true) : Launch (run x 11) (j+1) := by
  obtain ⟨w,e,f⟩ := h.next (show Check 35 (slot true) 32 [C,D,F] by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact .inl f
  · exact .inr (.inl f)
  exact .inr (.inr f)

theorem Ready.report (h : Ready x j true) (l : 137≤j) : Alarm x := by
  apply (Armed.Following.station (Or.inl h.live) l).2
  refine ⟨0,?_,?_⟩
  · simpa [run] using h.live
  exact h.launch

def feed (b : Bool) := if b then 0x1680ea9c7f2a else 0x680ea9c7f2a

theorem again (h : Prefix x j 45 (feed v)) :
    Ready x j false ∧ Prefix (run x 11) (j+1) 32 A ∧
    Ready (run x 22) (j+2) v := by
  refine ⟨h.shorten (by decide) (by cases v <;> decide +kernel),?_⟩
  rw [show (22:Nat)=11+11 by decide,run_add,show j+2=j+1+1 by omega]
  cases v
  · have q := h.forced (show Check 45 (feed false) 42 [0x27b2a9c7f2a] by decide +kernel)
    exact ⟨q.shorten (by decide) (by decide +kernel),q.forced (by decide +kernel)⟩
  have q := h.forced (show Check 45 (feed true) 40 [0x2b2a9c7f2a] by decide +kernel)
  exact ⟨q.shorten (by decide) (by decide +kernel),q.forced (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
