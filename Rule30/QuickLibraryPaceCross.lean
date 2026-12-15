import Rule30.QuickLibraryPaceTile

/-!
Crossing certificates. The same 198 sites return either incoming
tag unaltered, twelve ticks sooner when the address is high.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet Plan.Packed
set_option exponentiation.threshold 300

def pulse := 0xbc

def wait (a : Bool) := if a then 132 else 144

structure Cross (s : List Tile) (src dst t : Nat) : Prop where
  aligned : t%12=0
  pass : ∀ {x : Row} {j : Int}, Bed x j 11 s → Has x j 10 src →
    Has (run x t) (j-↑(span s)+↑t) 10 dst ∧ Guard x (j-↑(span s)) 11 t

variable {s : List Tile} {u : Tile} {src mid dst t v : Nat}

theorem Cross.cons (h : Cross [u] src mid t) (g : Cross s mid dst v) :
    Cross (u::s) src dst (t+v) := by
  have a := h.aligned
  have b := g.aligned
  refine ⟨by omega, ?_⟩
  intro x j bed ready
  have start : Bed x j 11 [u] := by rw [Bed];exact ⟨bed.head,trivial⟩
  obtain ⟨tagged,clock⟩ := h.pass start ready
  simp only [span,Nat.add_zero] at tagged clock
  have rest := (bed.tail.after clock).phase (q:=11) (by omega)
  obtain ⟨stop,finish⟩ := g.pass rest tagged
  have low := bed.tail.guard clock
  rw [show j-↑u.width+↑t-↑(span s)=j-↑u.width-↑(span s)+↑t by omega] at finish
  rw [span,show j-↑(u.width+span s:Nat)=j-↑u.width-↑(span s) by omega,run_add,
    show j-↑u.width-↑(span s)+↑(t+v:Nat)=j-↑u.width+↑t-↑(span s)+↑v by omega]
  exact ⟨stop,low.concat (finish.phase (by omega))⟩

theorem data (a : Bool) (d : Record) : Cross [.data d] (tag a) (tag (select a d)) 192 := by
  refine ⟨by decide, ?_⟩
  intro x j bed ready
  have h := crossing (d:=d) bed.head ready
  change Has _ (j-274+↑(192:Nat)) _ _ ∧ Guard _ (j-274) _ _
  rw [show j-274+↑(192:Nat)=j-82 by omega]
  exact h

private def joined (u : Tile) (src : Nat) := join 1 u.width (u.view 11) src

private def checked (u : Tile) (src dst loss t : Nat) :=
  joined u src % 2^(u.width+10) == joined u src &&
  Trace.accepts (fun k => edge (11+k)) dst 10 loss 0 (u.width+10) [joined u src] t

private theorem verified {loss : Nat} (h : checked u src dst loss t=true) (align : t%12=0) :
    Cross [u] src dst t := by
  refine ⟨align, ?_⟩
  intro x j bed ready
  have init : Has x (j-↑u.width) (u.width+10) (joined u src) :=
    bed.head.append (by rwa [Int.sub_add_cancel])
  rw [checked,Bool.and_eq_true,beq_iff_eq] at h
  have inList : Trace.window x (j-↑u.width) (u.width+10) ∈ [joined u src] := by
    rw [Trace.crop init (Nat.le_refl _),List.mem_singleton,h.1]
  have reached := Trace.sound inList h.2
  simpa only [span,Guard,Nat.add_zero,Nat.zero_add] using reached

private def delayLoss (a : Bool) :=
  if a then 0xf03cf879e79e79f9e7c3c0f3c0c0f0000
  else 0xf03cf879e70c0c0f0303c0f0000f03cf0000

def cueLoss := 0xf03e1c000

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem delay (a : Bool) : Cross [.delay] (tag a) (tag a) (wait a) := by
  apply verified (loss:=delayLoss a)
  · cases a <;> decide +kernel
  cases a <;> decide

theorem merge (a : Bool) : Cross [.merge] (tag a) pulse 84 := by
  apply verified (loss:=0xf03e1e79c30303c0f0000)
  · cases a <;> decide +kernel
  decide

theorem cue : Cross [.cue] pulse pulse 36 := by
  apply verified (loss:=cueLoss)
  · decide +kernel
  decide

end Rule30.Quick.Seven.Library.Braid.Pace
