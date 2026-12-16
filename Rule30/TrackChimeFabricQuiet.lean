import Rule30.TrackChimeFabricTails

/-! A diagnostic comparison. Keep the full initial observer but
replace every binary cell by zero. Its stationary alarm is then
silent for every input, including halting ones. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {p : CTS.Program}

def Quiet : Layer p → Prop
  | .working v => v.flag.guide=false ∧ v.flag.sample=false ∧ v.fire=false
  | _ => True

theorem silent {z : Layer p} (e : Quiet z) : trigger z=false := by
  cases z with
  | sea => rfl
  | stock => rfl
  | working => exact e.2.2

theorem suppress (d : Bool) (c : Fin 3) (g : Sieve.Flag) (r : Memory p) (i : Port p)
    (a : g.guide=false) (b : g.sample=false) :
    Quiet (.working (place d c g r i)) := by
  refine ⟨a,b,?_⟩
  cases r with
  | inl z => rfl
  | inr s => simp [place,compute,alarm,Sieve.Flag.expired,a,b]

theorem closed {l : Layer p} (h : Quiet l) (z : Layer p) : Quiet (update p l z false) := by
  cases l with
  | sea => exact True.intro
  | stock r =>
    cases z with
    | sea => exact True.intro
    | stock => exact True.intro
    | working y =>
      rw [update]
      split
      · exact suppress _ _ _ _ _ rfl rfl
      exact True.intro
  | working v =>
    have g : v.flag.guide=false := h.1
    cases z with
    | sea => exact suppress _ _ _ _ _ g rfl
    | stock => exact suppress _ _ _ _ _ g rfl
    | working y => exact suppress _ _ _ _ _ g rfl

def Dark (v : Cell p) := v.raw=false ∧ Quiet v.aux ∧ v.back=false

theorem preserved {l c r : Cell p} (a : Dark l) (b : Dark c) (d : Dark r) :
    Dark (rule p l c r) := by
  have h := closed a.2.1 c.aux
  have e : Rule30.localRule l.raw c.raw r.raw=false := by
    rw [a.1,b.1,d.1];rfl
  simp only [Dark,rule,e,d.2.2,silent h,Bool.or_false]
  exact ⟨True.intro,h,True.intro⟩

variable (p : CTS.Program) (w : Word)

def mute (x : Int) := {seed p w x with raw := false}

theorem noVoltage (x : Int) : Dark (mute p w x) := by
  refine ⟨rfl,?_,clear p w x⟩
  by_cases a : x<root p w
  · change Quiet (layer p w 0 x)
    rw [left _ _ _ _ a]
    exact True.intro
  by_cases b : root p w<x
  · change Quiet (layer p w 0 x)
    rw [right _ _ _ _ (by omega)]
    exact True.intro
  change Quiet (seed p w x).aux
  rw [show x=root p w by omega,reference]
  exact suppress _ _ _ _ _ rfl rfl

theorem off (t : Nat) (x : Int) : Dark (orbit p (mute p w) t x) := by
  induction t generalizing x with
  | zero => exact noVoltage _ _ _
  | succ t ih => exact preserved (ih _) (ih _) (ih _)

theorem disabled (t : Nat) : (orbit p (mute p w) t 0).back=false :=
  (off p w t 0).2.2

end Rule30.TrackChime.Fabric
