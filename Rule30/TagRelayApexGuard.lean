import Rule30.TagRelayApexVertical

/-! Several certified prefixes cover consecutive intervals of the same stationary column. Each intervening observation lies inside the corresponding forward light cone. -/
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

open Stride (elapsed checkSteps parse sound)
abbrev Spans := List (Nat × Nat × String)
def cover (i : Nibble) : Nat → Spans → Bool
  | u,[] => decide (tick i≤u)
  | u,(a,b,s)::xs =>
    decide (a≤u ∧ 2*a≤2825+b ∧ elapsed (parse s)=a) &&
      checkSteps (evolve (packed i) a) (2825+b-2*a) 3464 (packed i) (parse s) && cover i b xs

private theorem more (v m n : Nat) : evolve (evolve v m) n=evolve v (m+n) := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add,evolve]
  | succ m ih => rw [evolve,ih,Nat.succ_add,evolve]

theorem covered {x : Row} {i : Nibble} {t u : Nat} {xs : Spans}
    (h : Trigger x i) (ok : cover i u xs=true) (l : u≤t) (r : t<tick i) :
    run x t (-239)=(evolve (packed i) t).testBit (2825-t) := by
  have p := (fits i).1
  induction xs generalizing u with
  | nil =>
    rw [cover,decide_eq_true_eq] at ok
    omega
  | cons val xs ih =>
    obtain ⟨a,b,s⟩ := val
    rw [cover,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ha,hb,z⟩,q⟩,d⟩ := ok
    by_cases g : b≤t
    · exact ih d g
    have f := sound h.has q
    rw [z] at f
    have b := f.after (m:=2826-t) (t-a) (by omega)
    rw [←run_add,more,show a+(t-a)=t by omega] at b
    rw [b _ (by omega)]
    congr 1;omega


end Rule30.TagRelay.Apex
