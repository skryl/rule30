import Rule30.TrackLyricWestShadowRun

/-! Every compiled input on either universal Queue passes a complete
live replay of every other compiled CM2 computation, under a change
of starting address. This includes genuinely nonterminating inputs
and arbitrarily late false reports of every command count. -/
namespace Rule30.TrackLyric.West.Shadow
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1800

def binary (p : Two.CM.Table) (s : Two.CM.State) :=
  Fixed.input (Two.CM.program p) (Two.CM.start p s)
def twinBank (p : Two.CM.Table) (s : Two.CM.State) :=
  Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)

def copies (p : CTS.Program) (w : Word) (load : Two.CM.Table → Two.CM.State → Word) :=
  ∀cut,∃n,p.size ∣ n ∧ w.length<n ∧ ∀b s,
    let v := load b s
    cut<offset w n v ∧
    (∀m,chain p (Slots.trace p w) (offset w n v) m ↔ ∃t,report p ((Queue.code p).row v) m t) ∧
    ((∃m,chain p (Slots.trace p w) (offset w n v) m) ↔ Two.CM.Terminates b s)

theorem fixedLoaded (p : Two.CM.Table) (s : Two.CM.State) : binary p s≠[] := by
  have g : ∃v,binary p s=true::v :=
    Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input (Fixed.start (Universal.number
        (Two.CM.program p) (Two.CM.start p s))))
  obtain ⟨_,e⟩ := g
  rw [e];simp

theorem twinLoaded (p : Two.CM.Table) (s : Two.CM.State) : twinBank p s≠[] := by
  have g : ∃v,twinBank p s=true::v :=
    Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s)))
  obtain ⟨_,e⟩ := g
  rw [e];simp

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) : copies Fixed.source (binary p s) binary := by
  intro cut
  obtain ⟨n,h,l,d⟩ := completeRun Fixed.source (fixedLoaded p s) cut
  refine ⟨n,h,l,fun b t => ?_⟩
  obtain ⟨a,r,c⟩ := d (binary b t)
  exact ⟨a,r,c.trans ((Fixed.correct (Two.CM.program b) (Two.CM.start b t)).trans
    ((Two.CM.correct b t).trans (Two.CM.partialRun b t)))⟩

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    copies Twin.Fixed.program (twinBank p s) twinBank := by
  intro cut
  obtain ⟨n,h,l,d⟩ := completeRun Twin.Fixed.program (twinLoaded p s) cut
  refine ⟨n,h,l,fun b t => ?_⟩
  obtain ⟨a,r,c⟩ := d (twinBank b t)
  exact ⟨a,r,c.trans ((Twin.Fixed.correct (Two.CM.program b) (Two.CM.start b t)).trans
    ((Two.CM.correct b t).trans (Two.CM.partialRun b t)))⟩

def falseChains (p : CTS.Program) (w : Word) :=
  let f := Slots.trace p w
  (∀t,¬Slots.rings p f t) ∧ ∀cut m,∃q,cut<q ∧ chain p f q m ∧ ∃t,q<t ∧ f t=true

theorem fixedLoop (y : Nat) : falseChains Fixed.source (binary Two.CM.example3 ⟨0,0,y⟩) := by
  refine ⟨fun t a => ?_,anyCount Fixed.source (fixedLoaded _ _)⟩
  have e := (Slots.fixed Two.CM.example3 ⟨0,0,y⟩).mp ⟨t,a⟩
  exact Nat.lt_irrefl 0 ((Two.CM.example3_result 0 y).mp e)

theorem twinLoop (y : Nat) :
    falseChains Twin.Fixed.program (twinBank Two.CM.example3 ⟨0,0,y⟩) := by
  refine ⟨fun t a => ?_,anyCount Twin.Fixed.program (twinLoaded _ _)⟩
  have e := (Slots.twin Two.CM.example3 ⟨0,0,y⟩).mp ⟨t,a⟩
  exact Nat.lt_irrefl 0 ((Two.CM.example3_result 0 y).mp e)

end Rule30.TrackLyric.West.Shadow
