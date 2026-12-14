import Rule30.QuickMixerInput

/-!
A finite program ends by clearing the register. The fifteen-tick
driver then runs forever without either five-cell output.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (Rail packed rewind)
open Lifetime (InBox ground)
open Sampler (front rear resume rest)

private theorem bridge : ∀ i : Fin (front false 0).size, Lifetime.Witness (rear false 0)
    ((front false 0).get i.val) 0x890df3c76e5c3668c572a529d2a34078d182a4c8901c3058a1018201 i.val := by
  decide +kernel

theorem join {x : Nat} (h : Good false x) : InBox x (rear false 0) := by
  obtain ⟨i,e⟩ := h
  exact ⟨⟨_,(bridge i).1⟩,e.trans ((show (front false 0).get i.val=
    (front false 0).get i.val%65536 by unfold Lifetime.Box.get;omega).trans (bridge i).2)⟩

private theorem clock : prelude (ground 11)=ground 11 := by
  have a : ∀ i : Fin 30, rest i.val=Lifetime.cmd (11+i.val) := by decide +kernel
  have rev (i n : Nat) (l : i+n=30) :
      rewind (ground 41) rest i n=ground (11+i) := by
    induction n generalizing i with
    | zero => rw [show i=30 by omega];rfl
    | succ n ih =>
      have b : rest i=Lifetime.cmd (11+i) := a ⟨i,by omega⟩
      rw [rewind,ih _ (by omega),b,show 11+(i+1)=11+i+1 by omega,Lifetime.restore]
  have w := rev 0 30 (by decide)
  rw [show ground 41=ground 11 by rw [show 41=11+15+15 by decide,Lifetime.period,Lifetime.period]] at w
  exact w

private theorem stay {x : Nat} (h : Good false x) :
    Good false (resume x) ∧ run (packed (ground 11) x) 30=packed (ground 11) (resume x) ∧
    ∀ b d, d<30 → ¬(mark b).fires (run (packed (ground 11) x) d) := by
  have s : setUp (ground 11) x=packed (ground 11) x := by rw [setUp,clock]
  have m := start (ground 11) (join h)
  dsimp only at m
  rw [s] at m
  exact ⟨(prep (join h)).2.1,m.2.1,m.1⟩

theorem silent {x : Nat} (h : Good false x) (b : Bool) (t : Nat) :
    ¬(mark b).fires (run (packed (ground 11) x) t) := by
  by_cases l : t<30
  · exact (stay h).2.2 b _ l
  rw [show t=30+(t-30) by omega,run_add,(stay h).2.1]
  exact silent (stay h).1 b (t-30)
termination_by t

def tape : List Op → Rail
  | [] => back .clear (ground 11)
  | o::w => back o (tape w)

theorem stopped {u : Row} (h : Ready (tape []) u) (b : Bool) (t : Nat) :
    ¬(mark b).fires (run u t) := by
  by_cases l : t<54
  · have a := (instruction (o:=.clear) (r:=ground 11) h).1.outputs b t l
    simp [a]
  obtain ⟨x,v,g,rfl⟩ := h
  have a : run (packed (tape []) x) 54=packed (ground 11) (carry .clear x) :=
    (clear g).legal.final _
  rw [show t=54+(t-54) by omega,run_add,a]
  exact silent (clear g).next b _

end Rule30.Quick.Seven.Mixer
