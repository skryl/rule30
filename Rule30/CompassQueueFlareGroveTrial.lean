import Rule30.CompassQueueFlareGroveLink

/-! Uniform four-site alarm after arbitrarily many complete
generations. Every prior test has the same local alternative. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

open Cut.Double (Hit Miss hit missed Reports)

theorem yes (h : (padded i (true::v)).length=2^d) :
    let w := padded i (true::v)
    let k := base d+i
    First (input d w) (stepAt k) ∧
    (∀ j<k, Miss (pack d w) j) ∧ Hit (pack d w) k := by
  have p := counterpart h
  exact ⟨positive d i v h,fun _ l => missed (form _ _)
    (fun _ u => (p.1 _ (by omega)).2) (p.1 _ (by omega)).2,hit (form _ _) p⟩

theorem no (d : Nat) :
    let u := pack d (dark d)
    (∀ j, Active (atStep (input d (dark d)) j)) ∧
    (∀ k, Miss u k) ∧ ¬Cut.panel.eventually (Cut.Double.install.row u) ∧
      ¬rings (Cut.Double.install.row u) := by
  have a := circulating d
  have f := form d (dark d)
  refine ⟨negative d,fun _ => missed f (fun i _ => (a i).2) (a _).2,?_,?_⟩
  · intro e
    obtain ⟨i,v⟩ := (Cut.Double.allTicks f).mp e
    exact (a i).2 v
  rintro ⟨t,e⟩
  obtain ⟨i,v⟩ := (Cut.Double.intrinsic f).mp ⟨t,(Bell.Crest.Scan.Relay.literal _).mpr e⟩
  exact (a i).2 v

theorem exact (h : w.length=2^d) :
    let x := code.row (input d w)
    ((∀ j, Active (atStep (input d w) j)) ∧ ¬Cut.panel.eventually x ∧ ¬rings x) ∨
    ∃ i, i<2^d ∧ First (input d w) (stepAt (base d+i)) ∧
      Reports x (testAt (base d+i)) ∧ first x (deadline (base d+i)) := by
  rw [installed h]
  rcases split w with c|⟨i,v,rfl⟩
  · rw [h] at c
    rw [show w=dark d from c]
    exact .inl ⟨negative d,(no d).2.2⟩
  obtain ⟨p,_,_,_,_,r,f,_⟩ := yes h
  exact .inr ⟨i,by simp [padded] at h;omega,p,r,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
