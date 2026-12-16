import Rule30.CouplerTrailRead

/-! All commands after drainage are preserved with an exact
270-command shift for every independently selected tile. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

private theorem recurs (w : Word) (n p : Nat)
    (a : state source w (n+p)=state source w n) (g : 0<p)
    (h : line source w n≠[]) (t : Nat) : line source w t≠[] := by
  have v (j : Nat) : state source w (n+p*j)=state source w n := by
    induction j with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,state,Focus.Path.plus]
      change iterateSource next (state source w (n+p*j)) p=_
      rw [ih,state,←Focus.Path.plus]
      exact a
  intro e
  have l : t≤n+p*t := by have := Nat.le_mul_of_pos_left t g;omega
  have r := ForwardLoom.Bobbin.blank _ t (n+p*t-t) e
  rw [Nat.add_sub_of_le l] at r
  change (state source w (n+p*t)).tape=[] at r
  rw [v] at r
  exact h r

variable (a b : Bool)

theorem base (t : Nat) : atStep [] a b t=[] ↔ a≠b ∧ 82+15*a.toNat≤t := by
  cases a <;> cases b
  · exact iff_of_false (recurs (input [] false false) 63 5 rfl (by decide)
      (by decide +kernel) t) (by simp)
  · simpa [atStep,tape,input, Bool.toNat] using ForwardLoom.Bobbin.Logic.first
      (input [] false true) (n:=81) (by decide +kernel) rfl t
  · simpa [atStep,tape,input, Bool.toNat] using ForwardLoom.Bobbin.Logic.first
      (input [] true false) (n:=96) (by decide +kernel) rfl t
  · exact iff_of_false (recurs (input [] true true) 0 5 rfl (by decide)
      (by decide +kernel) t) (by simp)


variable (w : Word)

theorem continued (t : Nat) (g : endTime a b≤t) :
    atStep w a b (270*w.length+t)=atStep [] a b t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le g
  clear g
  induction u with
  | zero => exact restored w a b
  | succ u ih =>
    let k := endTime a b+u
    have h : table source (270*w.length+k)=table source k := by
      change birth (cursor (270*w.length+k))=birth (cursor k)
      congr 1
      apply Fin.ext
      change (270*w.length+k)%5=k%5
      omega
    change line source (input w a b) ((270*w.length+k)+1)=line source
      (input [] a b) (k+1)
    change line source (input w a b) (270*w.length+k)=line source (input [] a b) k at ih
    rw [HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick _ (input [] a b),h,ih]

theorem exact (t : Nat) :
    atStep w a b t=[] ↔ a≠b ∧ 270*w.length+82+15*a.toNat≤t := by
  by_cases g : 270*w.length+endTime a b≤t
  · have e := continued a b w (t-270*w.length) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at e
    rw [e,base];apply and_congr_right;intro _
    omega
  have h : atStep [] a b (endTime a b)≠[] := by
    have v := tailDone [] a b
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add] at v
    rw [v];exact (lookup a b).2.2.2
  have y := (not_congr (base a b (endTime a b))).mp h
  refine iff_of_false (fun q => ?_) (fun l => y ⟨l.1,by have := l.2;omega⟩)
  have z := ForwardLoom.Bobbin.blank (input w a b) t (270*w.length+endTime a b-t) q
  rw [Nat.add_sub_of_le (by omega)] at z
  exact h ((restored w a b).symm.trans z)

theorem answer : expires w a b ↔ a≠b :=
  ⟨fun ⟨t,h⟩ => ((exact a b w t).mp h).1,
    fun h => ⟨_,(exact a b w _).mpr ⟨h,Nat.le_refl _⟩⟩⟩

theorem active : live source (input w a b) (date w.length+1) :=
  fun i l h => by have e := ((exact a b w i).mp h).2;unfold date at l;omega

theorem head : (atStep w a b (date w.length)).head?=some true ↔ ¬expires w a b := by
  obtain ⟨u,h,_⟩ := generated w a b
  rw [answer,h]
  cases a <;> cases b <;> simp

end Rule30.Coupler.Corridor.Trail
