import Rule30.DoubleWideShort
import Rule30.DoubleWideShortReads

/-!
Finite observations on genuine forward launches, all with the same
base mask. Only the controller and the previously proved temporal
decoder are needed to certify the windows. No finite simulation of a
truncated row enters the proof.
-/
namespace Rule30.Double.Wide.Tests
open Mask (atTime first last span base)
open Stored (distance)

def window (s : State) (t : Nat) : Trace := fun i => run (warm base s) (t-i.val) 0
def label (s : State) (t : Nat) := Mask.value base s (↑t-64)
def literal (v : Nat) : Trace := fun i => v.testBit i.val
def primary : State := ⟨9,5,2⟩

theorem inspect_window (s : State) (t : Nat) (l : 8≤t) :
    inspect (window s t)=label s t := by
  unfold window
  rw [inspect_eq (fun i => run (warm base s) (t-i) 0),label,← short_temporal]
  apply short_eq
  intro i hi
  rw [warm_at,show (↑(t-i:Nat):Int)-64-64*last base s=
    ↑t-64-64*last base s-↑i by omega]

private def controller (s : State) (t : Nat) :=
  if t≤98 then early (Wide.word s) (98-t) else false

private theorem before (s : State) (date : first base s=4) (t : Nat) (b : t<104) :
    run (warm base s) t 0=controller s t := by
  have c := Mask.span_eq base s
  have g : (compiler base).gap base s=222+64*span base s := by
    change 80+64*span base s+64*2+14=_
    omega
  rw [warm_at,controller]
  split
  · rename_i l
    let r := 98-t
    rw [show (↑t:Int)-64-64*last base s= -↑((compiler base).gap base s+r:Nat)
      by unfold r;omega,early_sample,early]
    change (if r<30 then _ else false)=(if r<30 then _ else false)
    split
    · rw [show 4002-r=64*62+(34-r) by omega,power_plus,power_sweep,power_sweep,
        code_steps,← Mask.atTime_nat,Mask.atTime_add]
      have start : (compiler base).origin base s=2 := by
        change first base s-2=2
        omega
      rw [start,show (2:Int)+↑(62:Nat)=↑(64:Nat) by decide,Mask.atTime_nat,
        ← code_steps,show 64*64=4096 by decide,code_period,code,Mask.lift_base]
    · rfl
  rename_i l
  let j := 240-t
  have lt : j<142 := by unfold j;omega
  rw [show (↑t:Int)-64-64*last base s= -↑(distance base s+j:Nat)
      by unfold j distance;omega,prefix_sample _ _ lt,bits_blank _ (by unfold j;omega)]

private theorem seen (s : State) (t w : Nat) (date : first base s=4)
    (b : t<104) (h : ∀ i : Fin 9, controller s (t-i.val)=w.testBit i.val) :
    window s t=literal w := by
  funext i
  exact (before s date _ (by omega)).trans (h i)

private theorem reported (s : State) (t : Nat) (l : 8≤t) (w : Nat)
    (nz : label s t≠0)
    (ok : ∀ v : Fin 4, v.val=label s t → ∀ i : Fin 9, Pulse.slot v i.val=w.testBit i.val) :
    window s t=literal w := by
  let a := fun i : Nat => run (warm base s) (t-i) 0
  have r : Pulse.decode a=label s t := by
    rw [label,← temporal]
    apply Pulse.decode_eq
    intro i hi
    rw [show a i=run (warm base s) (t-i) 0 by rfl,warm_at,
      show (↑(t-i:Nat):Int)-64-64*last base s=↑t-64-64*last base s-↑i by omega]
  obtain ⟨v,_,agree⟩ := Pulse.from_positive (r.symm ▸ nz : Pulse.decode a≠0)
  have eq : v.val=label s t := by
    rw [← r,Pulse.decode_eq agree]
    exact (show ∀ j : Fin 4, j.val=Pulse.decode (Pulse.slot j) by decide) v
  funext i
  exact (agree _ i.isLt).trans (ok v eq i)

/-- A controller false positive for any rule that uses the literal
eight-bit joint code from the narrower implementation. -/
theorem alias : window primary 98=literal 489 :=
  seen primary 98 489 (by decide +kernel) (by decide) (by decide +kernel)

theorem joint : window primary 384=literal 233 :=
  reported primary 384 (by decide) 233 (by decide) (by decide +kernel)

theorem collision :
    (∀ i : Fin 8, run (warm base primary) (98-i.val) 0=
      run (warm base primary) (384-i.val) 0) ∧
    label primary 98=0 ∧ label primary 384=3 := by
  refine ⟨?_,by decide +kernel⟩
  intro i
  let j : Fin 9 := ⟨i.val,by omega⟩
  have same : ∀ i : Fin 8, (489:Nat).testBit i.val=(233:Nat).testBit i.val := by decide
  exact (congrFun alias j).trans ((same i).trans (congrFun joint.symm j))

theorem no_eight (f : (Fin 8 → Bool) → Bool) :
    ¬∀ t : Nat, 8≤t →
      (f (fun i => run (warm base primary) (t-i.val) 0)=true ↔ label primary t=3) := by
  intro h
  obtain ⟨eq,a,b⟩ := collision
  have p := (h 384 (by decide)).mpr b
  rw [← funext eq] at p
  have := (h 98 (by decide)).mp p
  omega

/-- The word v occurs with the indicated report. -/
def Seen (v report : Nat) :=
  ∃ s t, 8≤t ∧ window s t=literal v ∧ label s t=report

private theorem silent (s : State) (t w : Nat) (d : first base s=4) (a : 8≤t)
    (b : t<104) (h : ∀ i : Fin 9, controller s (t-i.val)=w.testBit i.val) :
    Seen w 0 := by
  refine ⟨s,t,a,seen s t w d b h,?_⟩
  by_cases e : label s t=0
  · exact e
  have := Mask.value_bounds e
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem examples :
    Seen 233 3 ∧ Seen 105 2 ∧ Seen 489 0 ∧
    Seen 229 0 ∧ Seen 253 0 ∧ Seen 241 0 ∧
    Seen 137 0 ∧ Seen 200 0 ∧ Seen 168 0 ∧
    Seen 177 1 ∧ Seen 176 0 ∧ Seen 161 0 ∧ Seen 145 0 := by
  refine ⟨⟨primary,384,by decide,joint,by decide⟩,?_,⟨primary,98,by decide,alias,by decide⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨primary,320,by decide,
      reported primary 320 (by decide) 105 (by decide) (by decide +kernel),by decide⟩
  · exact silent ⟨13,5,2⟩ 95 229 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact silent primary 95 253 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact silent ⟨12,4,5⟩ 94 241 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact silent ⟨10,7,2⟩ 97 137 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact silent ⟨10,4,3⟩ 101 200 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact silent ⟨12,4,5⟩ 101 168 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact ⟨⟨4,4,5⟩,320,by decide,
      reported ⟨4,4,5⟩ 320 (by decide) 177 (by decide) (by decide +kernel),by decide⟩
  · exact silent ⟨4,4,5⟩ 102 176 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact silent ⟨4,4,5⟩ 76 161 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  exact silent ⟨7,4,5⟩ 98 145 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

end Rule30.Double.Wide.Tests
