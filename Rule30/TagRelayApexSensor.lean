import Rule30.TagRelayApexBeat
import Rule30.TagRelayApexStockCode

/-! An arbitrary east beyond the phase word cannot alter the stationary column. This includes the 662 ticks before the pulse enters the lane. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

def sensor : Int := -884

namespace Fixed

def startup : Nat :=
  0x3ec0dfd1579232be41c90f7de9b594827965de1fa5608efdd8812ab740c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000382061

def baseline (t : Nat) :=
  if t<662 then startup.testBit t else bit (-164+10*↑(t-662:Nat))

def tone (i : Nibble) (t : Nat) :=
  if i=5 ∧ t=2115 then true else baseline t

private def samples : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,v => decide (v.testBit (661-t)=startup.testBit t) && samples k (t+1) (evolve v 1)

private theorem sound {k t v s : Nat} (h : samples k t v=true) (l : s<k) :
    (evolve v s).testBit (661-(t+s))=startup.testBit (t+s) := by
  induction k generalizing t v s with
  | zero => omega
  | succ k ih =>
    rw [samples,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | zero => simpa [evolve] using h.1
    | succ s =>
      rw [show t+s.succ=t+1+s by omega]
      exact ih h.2 (by omega)

private theorem initChecked : samples 662 0 (shared >>> 2422)=true := by decide +kernel

variable {x : Row} {i : Nibble} {t : Nat}

theorem before (g : Ready x lower i) (l : t<662) :
    run x t sensor=startup.testBit t := by
  have p : Has x (-1545) 1323 (shared >>> 2422) := by
    intro k u
    rw [Nat.testBit_shiftRight,g.base _ (by omega),lower,if_neg (by omega)]
    congr 1; omega
  have e := (p.after t (m:=662-t) (by omega)) (661-t) (by omega)
  rw [show -1545+↑t+↑(661-t:Nat)=sensor by unfold sensor;omega] at e
  rw [←e]
  simpa using sound initChecked l

theorem trace (g : Ready x lower i) (t : Nat) :
    run x t sensor=tone i t := by
  by_cases h : t<662
  · rw [before g h,tone,if_neg (by omega),baseline,if_pos h]
  have e := (transmit g).hears (t-662)
  rw [start,Fir.view_run,view,←run_add,show 662+(t-662)=t by omega] at e
  change run x t sensor=_ at e
  rw [e,beat,tone,baseline,if_neg h,stock]
  simp only [show t-662=1453 ↔ t=2115 by omega]
  split
  · rfl
  exact bit.same (by omega)

theorem changed (g : Ready x lower i) (t : Nat) :
    run x t sensor≠baseline t ↔ i=5 ∧ t=2115 := by
  rw [trace g,tone]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    decide
  simp_all

end Fixed


end Rule30.TagRelay.Apex
