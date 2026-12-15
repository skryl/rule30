import Rule30.DoubleTapeQuadGateCode
import Rule30.DoubleTapeQuadSensitive

/-!
Fixed guard width for arbitrary byte strings. Each probe is over
before the byte issues, preserving both its launch label and its
complete arithmetic trace.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Arithmetic Two.Feedback
open Five.Triple (Kind Flags)
open Five.PairLatch (value)
set_option Elab.async false

def sensor := alarm 6

def channel (p : Stream) (r : Schedule) (n : Nat) : Channel p n where
  delay := delay 3
  floor := floor 3 p r n
  issue := by
    intro i x s lt d m
    exact (Ready.launch (k:=3) (p:=p) (r:=r) (n:=n) ⟨d,m⟩ lt).2

def Uniform (p : Stream) := ∀ i,(p i).period=9170

variable {p : Stream} {r : Schedule} {n i j t : Nat} {s : State} {x : Row}

theorem span (p : Stream) (r : Schedule) (n : Nat) :
    (channel p r n).span=39140 := rfl

theorem ready (p : Stream) (r : Schedule) (n : Nat) (s : State) :
    (channel p r n).Ready 0 (input 3 p r n s) s := loaded _ _ _ _ _

theorem Uniform.fits (h : Uniform p) (n : Nat) : Fits 3 p n := by
  refine ⟨by decide,fun i _ => ?_⟩
  rw [h i];decide

theorem Uniform.step (h : Uniform p) (i : Nat) : period 3 p i=39140 := by
  rw [period,h i];rfl

theorem Uniform.ticks (h : Uniform p) (i : Nat) : clock 3 p i=39140*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [clock,ih,h.step,Nat.mul_succ]

theorem Uniform.report (h : Uniform p) (r : Schedule) (n : Nat) (s : State) (t : Nat) :
    sensor.fires (run (input 3 p r n s) t) ↔
      ∃ i, i<n ∧ t=39140*i+3330 ∧ (r i).enabled=true ∧ Stream.state p s i=(r i).target := by
  rw [sensor,show 6=2*3 by rfl,exact_time (h.fits n)]
  simp only [h.ticks]

theorem bank (u : Arithmetic.Bank) (g : Kind) (r : Schedule) (s : State) :
    let x := input 3 (u.script g) r u.n s
    u.trace g (Arithmetic.Bank.rows x 39140 29970) s u.n ∧ Mode (run x (39140*u.n)) (u.next g s) := by
  have a : Arithmetic.Channel.Fits (u.script g) 0 u g := by
    intro j _
    rw [Nat.zero_add]
  have h := (ready (u.script g) r u.n s).send a (by omega)
  exact ⟨h.1,h.2.2⟩

theorem observed (u : Arithmetic.Bank) (g : Kind) (r : Schedule) (s : State) (t : Nat) :
    sensor.fires (run (input 3 (u.script g) r u.n s) t) ↔
      ∃ i, i<u.n ∧ t=39140*i+3330 ∧ (r i).enabled=true ∧ u.state g s i=(r i).target :=
  Uniform.report (u.period g) r u.n s t

theorem relay (u : Arithmetic.Bank) (s : State) (i : Nat) :
    (u.state .relay s (i+1)).val=3-(s.val-value (u.lower (i+1))) := by
  rw [(u.carried .relay s i).2]
  exact Flags.shortage s _ (by rw [u.length];omega)

theorem initial (u : Arithmetic.Bank) (i : Nat) :
    (u.state .initial 3 (i+1)).val=min (value (u.lower (i+1))) 3 := by
  rw [(u.carried .initial 3 i).2]
  change ((Flags.requests 3).next _).state.val=_
  rw [Flags.shortage 3 _ (by rw [u.length];omega),show (3:State).val=3 by rfl]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
