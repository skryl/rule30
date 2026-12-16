import Rule30.CopperGuardHarborPortResult

/-! Only five kinds of failure can follow a successful pass.
The repeated operand 42 always earns at least one more return,
even with an arbitrary suffix. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}


def fail (v : Nat) := v ∈ [1,25,33,34,57]
def Legal (x : Row) := hold x ∨ fail (data x)
def longer (x : Row) := word x 48 8

def nextMask : Nat := Center.Masks.repeatBlock 64 0x600044606000446 2
def goodMask : Nat := Center.Masks.repeatBlock 64 0x400044004000444 2

def prev : Nat → Nat → Nat → Nat
  | _,0,s => s
  | p,d+1,s => pre 8 (guide p) (prev (p+1) d s)

private theorem table :
    (goodMask &&& prev 0 20 nextMask=goodMask) ∧
    (∀j : Fin 4,(prev 0 20 goodMask).testBit (42+64*j.val)=true) ∧
    (∀j : Fin 256,
      (goodMask.testBit j.val=true ↔ lag (j.val%64)=21) ∧
      (nextMask.testBit j.val=true ↔ lag (j.val%64)=21 ∨ fail (j.val%64))) := by
  unfold fail
  decide +kernel

theorem small (x : Row) : longer x%64=data x := by
  have v := Center.Reverse.crop x 48 7
  have u := Center.Reverse.crop x 48 6
  change word x 48 8%128=word x 48 7 at v
  change word x 48 7%64=word x 48 6 at u
  unfold longer data
  omega

theorem masks8 (x : Row) :
    (goodMask.testBit (longer x)=true ↔ hold x) ∧
    (nextMask.testBit (longer x)=true ↔ Legal x) := by
  have m := table.2.2 ⟨longer x,short _ 48 8⟩
  dsimp only at m
  rw [small] at m
  exact m

theorem advance (h : ∀i<d,run x i 47=guide (p+i))
    (e : (prev p d s).testBit (longer x)=true) :
    s.testBit (longer (run x d))=true := by
  induction d generalizing p x with
  | zero => exact e
  | succ d ih =>
    have b : ∀i<d,run (step x) i 47=guide (p+1+i) := by
      intro t l
      rw [show p+1+t=p+(t+1) by omega,
        show run (step x) t=run x (t+1) by rw [Nat.add_comm t 1,run_add];rfl]
      exact h _ (by omega)
    rw [prev,←(show x 47=guide p by simpa using h 0 (by omega))] at e
    rw [Nat.add_comm d 1,run_add]
    exact ih b (pre_step x 47 8 _ e)

theorem Ready.west (h : Ready x) (v : hold x) (t : Nat) (l : t<20) :
    run x t 47=guide (0+t) := by
  rw [Nat.zero_add]
  exact (h.before (t:=t) (by omega) (by unfold hold at v;omega) _ (by omega)).read (by omega)

theorem Ready.nextLegal (h : Ready x) (v : hold x) : Legal (run x 20) := by
  have e := congrArg (fun z : Nat => z.testBit (longer x)) table.1
  dsimp only at e
  rw [Nat.testBit_and,(masks8 x).1.mpr v,Bool.true_and] at e
  exact (masks8 _).2.mp (advance (h.west v) e)

theorem Ready.repeat (h : Ready x) (v : data x=42) :
    hold x ∧ hold (run x 20) := by
  have g : hold x := by rw [hold,v];decide +kernel
  refine ⟨g,(masks8 _).1.mp (advance (h.west g) ?_)⟩
  have a := small x
  have b : longer x<256 := short _ 48 8
  have e := table.2.1 ⟨longer x/64,by omega⟩
  dsimp only at e
  rwa [show 42+64*(longer x/64)=longer x by omega] at e

theorem Fault.next (u : Fault x k) (h : Ready x) (l : Legal x) :
    fail (data (trial x k)) := by
  apply Or.resolve_left _ u.2
  cases k with
  | zero => exact l
  | succ k =>
    have a : Passes x k := fun j r => u.1 _ (by omega)
    rw [trial,Nat.mul_succ,run_add]
    exact (a.restored h).nextLegal (u.1 _ (by omega))


end Port

end Rule30.Copper.GuardHarbor
