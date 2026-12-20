import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactEdit

/-!
Every Boolean function of the two Watch contact bits writes
its answer directly into the second queue slot. All 16 choices
use the same footprint and schedule, with no other input copies.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
open StripPlan (Part)
open StripPlan.Ring (field Regular)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 54000
set_option maxHeartbeats 85000000
set_option Elab.async false

abbrev Truth := Bool → Bool → Bool
def index (f : Truth) : Fin 16 :=
  ⟨(f false false).toNat+2*(f false true).toNat+4*(f true false).toNat+
    8*(f true true).toNat,by
    generalize f false false=a
    generalize f false true=b
    generalize f true false=c
    generalize f true true=d
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
def plateCode (i : Fin 16) : Nat :=
  [0x4487fc,0x55394c,0x862f28,0x2ae3d0c,0x185ac94,0x201e3cb,0x4a3358,0x20e3445,
   0x20e1ea7,0x1abbab,0x201ca31,0xa248cc,0x2ae172c,0x860ccc,0x551151,0x51ec3f][i.val]?.getD 0
def adapter (f : Truth) : Part :=
  ⟨26,15,plateCode (index f),by decide,(by decide : ∀i,plateCode i<2^26) _⟩
def setup (f : Truth) (n : Nat) : Nat → Part
  | 0 => adapter f
  | i+1 => plan n i

theorem check : ∀i : Fin 16,∀s b : Bool,∀u : Fin 128,
    advance (2^26*(4096*u.val+pair s b)+plateCode i) 15%32768=
      word (code (i.val.testBit (state s b).val)) := by
  decide +kernel

theorem correct (f : Truth) (s b : Bool) (u : Fin 128) :
    advance (2^26*(4096*u.val+pair s b)+(adapter f).code) 15%32768=word (code (f s b)) := by
  have h := check (index f) s b u
  have a : (index f).val.testBit (state s b).val=f s b := by
    change ((f false false).toNat+2*(f false true).toNat+4*(f true false).toNat+
      8*(f true true).toNat).testBit (state s b).val=f s b
    cases s <;> cases b <;>
      generalize f false false=x <;> generalize f false true=y <;>
      generalize f true false=r <;> generalize f true true=t <;>
      cases x <;> cases y <;> cases r <;> cases t <;> decide
  rw [a] at h
  exact h

theorem installed (f : Truth) (n : Nat) : StripPlan.Ring.Positive (setup f n) := by
  intro i
  cases i with
  | zero => exact (by decide : 0<26)
  | succ i => exact positive n i

theorem regularSetup (f : Truth) (n : Nat) : Regular (field (setup f n) 0) := by
  apply StripPlan.Ring.regularField (s:=1) (l:=n+2)
  refine ⟨by omega,?_⟩
  intro i l
  cases i with
  | zero => omega
  | succ i =>
    rw [show i+1+(n+2)=i+(n+2)+1 by omega,setup,setup,(cycle n).2 _ (by omega)]

theorem tail (f : Truth) (n i : Nat) : field (setup f n) 1 i=field (plan n) 0 i := by
  have h (i u : Nat) : StripPlan.Ring.reg (setup f n) i (u+1)=StripPlan.Ring.reg (plan n) i u := by
    induction i generalizing u with
    | zero => rfl
    | succ i ih =>
      rw [StripPlan.Ring.reg,StripPlan.Ring.reg,setup,setup,ih,ih]
  exact congrArg (fun m => m.testBit ((plan n 0).width-1)) (h i 0)

variable {x : Row} {j : Int} {s b : Bool} {n : Nat} {f : Truth}

theorem write (h : Pair x j s b) (g : StripPlan.Ring.Loaded x j (setup f n) 0) :
    Live (frame x 15) (j-26) n 0 (code (f s b)) := by
  obtain ⟨u,v⟩ := Burst.room h (by cases s <;> cases b <;> decide) 7
  have p : StripPlan.Ready x j [adapter f] := g.ready (installed f n) 1
  have y := HiddenTile.Pace.join p.first v (adapter f).bound
  refine ⟨(steps y 15).trim (Nat.le_refl _) (correct f s b u),?_⟩
  have z := g.next (installed f n) (by
    intro i l
    change i+26<30 at l
    rw [h i (by omega)]
    exact (by decide : ∀s b : Bool,∀i : Fin 4,(pair s b).testBit i.val=false) s b ⟨_,by omega⟩)
  intro i
  exact (z i).trans (tail f n i)

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
