import Rule30.DoubleRelayBobbinTrackSoloFenceReefLiteral

/-! A one-site causal check on the actual generated output token. Both diagnostic branches have the same first two consecutive lows and differ in the later answer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply
open Script (Maps Cmd token Holds replace)
open Routing

def date (fs : Maps) := 6+Script.ticks (work fs)
def pin (fs : Maps) := endSite (distance fs)+6
def trial (fs : Maps) (x : Row) (b : Bool) :=
  replace (run x (date fs)) (pin fs) (token b)

variable {fs : Maps} {x : Row}

theorem timing (fs : Maps) : date fs+12=landing fs ∧
    date fs+(12+(30*distance fs+5))=call fs := by
  have h := length fs
  unfold date Script.ticks landing distance call
  omega

theorem Equipped.outlet (h : Equipped fs x) :
    Op.LeftEq (Script.atSite (run x (date fs)) (pin fs)) tail ∧
    Holds (run x (date fs)) (pin fs) (token (output fs x)) := by
  have a : Ready x (launch fs) (.select::work fs) := h
  have w := Ready.prefix (cs:=work fs) (bs:=[])
    (by simpa using a.next.2) (Script.capture a.next.1)
  dsimp only at w
  have l := length fs
  rw [←run_add,evaluate,show launch fs-3-Script.drift (work fs)=pin fs by
    unfold launch Script.drift pin endSite distance;omega] at w
  exact w

theorem sample {y : Row} {d : Int} {b : Bool} (h : Holds y d (token b)) :
    y d=false ∧ y (d+1)=!b ∧ y (d+2)=true := by
  have g (j : Nat) (l : j<3) : y (d+j)=(Script.code (token b)).testBit j := by
    simpa [Script.atSite] using (h j l).symm
  have a : y d=(Script.code (token b)).testBit 0 := by simpa using g 0 (by omega)
  rw [a,show y (d+1)=_ from g 1 (by decide),show y (d+2)=_ from g 2 (by decide)]
  cases b <;> decide

theorem Equipped.change (h : Equipped fs x) (b : Bool) (i : Int) :
    trial fs x b i≠run x (date fs) i ↔ i=pin fs+1 ∧ b≠output fs x := by
  have u := sample h.outlet.2
  have v := sample (Script.replaced (run x (date fs)) (pin fs) (token b))
  change trial fs x b (pin fs)=false ∧ trial fs x b (pin fs+1)=!b ∧
    trial fs x b (pin fs+2)=true at v
  by_cases a : i=pin fs+1
  · rw [a,u.2.1,v.2.1]
    simp
  rw [iff_false_intro (show ¬(i=pin fs+1 ∧ b≠output fs x) from fun w => a w.1)]
  by_cases k : pin fs≤i ∧ i<pin fs+3
  · rcases (show i=pin fs ∨ i=pin fs+2 by omega) with rfl|rfl
    · simp [u.1,v.1]
    simp [u.2.2,v.2.2]
  simp [trial,replace,k]

theorem Equipped.redirect (h : Equipped fs x) (b : Bool) :
    Header (run (trial fs x b) 12) (distance fs) b := by
  have q : Op.LeftEq (Script.atSite (trial fs x b) (pin fs)) tail := by
    intro i l
    rw [Script.atSite,trial,replace,if_neg (by omega)]
    exact h.outlet.1 i l
  have m := couple q (Script.replaced _ _ _)
  rw [pin,Int.add_sub_cancel] at m
  exact ⟨m.1,m.2⟩

/-- The separate one-site intervention is at the last stored
selector, before either terminal command runs. No clock information
is supplied to the listener in either trial. -/
theorem Equipped.intervene (h : Equipped fs x) (b : Bool) :
    let t := 12+(30*distance fs+5)
    let y := trial fs x b
    First y t ∧ run y (t+12) 0=b := by
  have a := h.redirect b
  have l : 0<distance fs := by have := nonempty fs;unfold distance;omega
  have k := a.answer l (by unfold distance;omega)
  rw [←run_add,←Nat.add_assoc] at k
  refine ⟨?_,k⟩
  have w (j : Nat) (g : j≤12) :
      run (trial fs x b) j 0=run x (date fs+j) 0 := by
    rw [run_add]
    apply light_cone
    intro i _ r
    have m : i≠pin fs+1 := by unfold pin endSite;omega
    exact Classical.byContradiction (fun e => m ((h.change b i).mp e).1)
  constructor
  · rw [bell,Nat.add_assoc,run_add _ 12,run_add _ 12]
    exact (a.first l).1
  intro i m u
  by_cases z : i<12
  · apply h.first.2 (date fs+i) (by have := timing fs;omega)
    rw [bell,Nat.add_assoc]
    rw [bell,w i (by omega),w (i+1) (by omega)] at u
    exact u
  apply (a.first l).2 (i-12) (by omega)
  rw [bell,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
  exact u

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
