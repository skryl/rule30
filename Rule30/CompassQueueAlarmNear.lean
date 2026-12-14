import Rule30.CompassQueueAlarmCode
import Rule30.Carrier

/-!
Every four-bit word occurs at each site on the entire left half-line
of one nonhalting example. An exact period on a *finite* number of
left-moving diagonals transports the finite check to arbitrarily
distant fixed sites.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
open Plan.Packed (ones update)
open Packet (Has evolve)
open Carrier (ray Agree)

def short := (code repeatOne).row [true]

private theorem seed_has (n : Nat) : Has seed (-1150) n (15 <<< 1150) := by
  intro i _
  rw [Nat.testBit_shiftLeft,show 15=ones 4 by decide,Plan.Packed.ones_bit,seed_bit]
  by_cases e : i ≥ 1150
  · simp [e, show i-1150<4 ↔ 0 ≤ (-1150:Int)+i ∧ (-1150:Int)+i ≤ 3 by omega]
  simp [e,show ¬(0 ≤ (-1150:Int)+i ∧ (-1150:Int)+i ≤ 3) by omega]

private theorem advance (x t : Nat) : evolve x (t+1)=update 1 (evolve x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [evolve,ih,evolve]

def strip : Nat → Nat
  | 0 => evolve (15 <<< 1150) 449
  | t+1 => update 1 (strip t)

theorem strip_eq (t : Nat) : strip t = evolve (15 <<< 1150) (449+t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [strip,ih,←Nat.add_assoc,advance]

/-- Bit zero represents absolute site −906 throughout the check. -/
def row (t : Nat) := strip t >>> (244-t)

theorem row_bit (t i : Nat) (ht : t≤244) :
    (row t).testBit i = run short t (-906+i) := by
  have h := (seed_has (244-t+i+1+2*(449+t))).after (m:=244-t+i+1) (449+t)
    (Nat.le_refl _) (244-t+i) (by omega)
  rw [row,Nat.testBit_shiftRight,strip_eq,h,short,orbit,stamped,
    show 64*(body [true]+1)+1=449 by decide +kernel,Ruler.frame]
  congr 1
  omega

set_option Elab.async false

def nearCheck (vertical : Bool) (p : Nat) :=
  anyMask (fun t => mask 912 p (fun r => row (t+dt vertical r) >>> dx vertical r) 4) 206

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ (vertical : Bool) (p : Fin 16),
    nearCheck vertical p.val &&& ones 912 = ones 912 := by decide +kernel

theorem near (i : Int) (lo : -906 ≤ i) (hi : i<6) (v : Bool) (p : Nat) (hp : p<16) :
    ∃ t<206, Hit v short i t p := by
  have fit : (i+906).toNat<912 := by omega
  obtain ⟨t,ht,h⟩ := anyMask_sound (ones_hit (table v ⟨p,hp⟩) fit)
  refine ⟨t,ht,?_⟩
  intro r hr
  have a := mask_sound fit h r hr
  dsimp only at a
  rw [Nat.testBit_shiftRight,row_bit _ _ (by unfold dt; split <;> omega),
    show (-906:Int)+↑(dx v r+(i+906).toNat)=i+↑(dx v r) by omega] at a
  exact a

set_option maxRecDepth 20000 in
private theorem strip_return :
    row 8 &&& ones 232 = (row 0 >>> 8) &&& ones 232 := by decide +kernel

private theorem dark (t : Nat) (j : Int) (h : j < -898) : ray short t j = false := by
  rw [ray,short,orbit,stamped,show 64*(body [true]+1)+1=449 by decide +kernel,Ruler.frame]
  apply ((panel repeatOne).e.start.after _).2
  change _ < (0:Int)-_
  omega

theorem left_period : Agree (-667) (ray short 8) short := by
  intro j hj
  by_cases lo : j < -898
  · have h := dark 0 j lo
    rw [dark 8 j lo]
    simpa [ray,run] using h.symm
  let i := (j+898).toNat
  have hi : i<232 := by unfold i; omega
  have e := congrArg (fun z => Nat.testBit z i) strip_return
  dsimp only at e
  rw [Nat.testBit_and,Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true hi,
    Bool.and_true,Bool.and_true,Nat.testBit_shiftRight,row_bit _ _ (by decide),
    row_bit _ _ (by decide),run,show (-906:Int)+↑i=j-8 by unfold i;omega,
    show (-906:Int)+↑(8+i)=j by unfold i;omega] at e
  exact e

theorem left_cycle (m t : Nat) (j : Int) (h : j+t ≤ -667) :
    run short (8*m+t) (j-↑(8*m:Nat)) = run short t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := left_period.after (8*m+t) (j+t) h
    rw [← Carrier.add,ray,ray,show 8+(8*m+t)=8*(m+1)+t by omega,
      show j+↑t-↑(8*(m+1)+t) = j-↑(8*(m+1):Nat) by omega,
      show j+↑t-↑(8*m+t) = j-↑(8*m:Nat) by omega] at e
    exact e.trans ih

/-- The same one-bit nonhalting word suffices at every site i < 6. -/
theorem left (i : Int) (hi : i<6) (v : Bool) (p : Nat) (hp : p<16) :
    ∃ t, Hit v short i t p := by
  by_cases lo : -906 ≤ i
  · obtain ⟨t,_,h⟩ := near i lo hi v p hp
    exact ⟨t,h⟩
  let m := ((-898-i)/8).toNat
  let k := i+↑(8*m:Nat)
  have range : -905 ≤ k ∧ k≤ -898 := by unfold k m; omega
  obtain ⟨t,ht,h⟩ := near k (by omega) (by omega) v p hp
  refine ⟨8*m+t,?_⟩
  intro r hr
  have e := left_cycle m (t+dt v r) (k+dx v r)
    (by cases v <;> simp [dt,dx] <;> omega)
  rw [show k+↑(dx v r)-↑(8*m:Nat) = i+↑(dx v r) by unfold k;omega,←Nat.add_assoc] at e
  exact e.trans (h r hr)

end Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
