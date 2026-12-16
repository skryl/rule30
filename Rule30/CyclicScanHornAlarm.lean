import Rule30.CyclicScanHornMark

/-! A single stationary heartbeat and a single spatial detector cover all ordinary ticks. Any two surviving branches have identical traces. The only trace differences on terminating branches are the missing highs. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

variable {x y : Row} {p q : Nat} {a b c d : Bool}

theorem Ready.alarm (h : Ready x p q a b) (t : Nat) :
    (found x t ↔ signal p q a b t) ∧ (detector.fires (run x t) ↔ signal p q a b t) :=
  ⟨(Aligned.decode h t).trans (timed _ _ _ _ _),(Aligned.detect h t).trans (timed _ _ _ _ _)⟩

theorem Ready.high (h : Ready x p q a b) (j : Nat) :
    run x (tick j+1438) sensor=false ↔ line p q a b j=[] := by
  rw [show tick j+1438=anchor (4*j)+486 by unfold tick anchor period;omega,
    Aligned.hears h _ _ (by decide),probe,programStep,heard,ended,←marked]
  split
  · rename_i z
    exact iff_of_true rfl ((mark _).mp z.1)
  rename_i z
  exact iff_of_false (by decide) (fun e => z ⟨(mark _).mpr e,rfl⟩)

theorem Ready.identical (g : Ready x p q a b) (h : Ready y p q c d) (t : Nat)
    (u : ∀j,t=tick j+1438 → (line p q a b j=[] ↔ line p q c d j=[])) :
    run x t sensor=run y t sensor := by
  apply Aligned.trace g h
  intro k l
  rw [activeAt,activeAt]
  simp only [ended] at u
  constructor
  · rintro ⟨j,rfl,z⟩
    exact ⟨_,rfl,(u j (by unfold tick;unfold period at l;omega)).mp z⟩
  rintro ⟨j,rfl,z⟩
  exact ⟨_,rfl,(u j (by unfold tick;unfold period at l;omega)).mpr z⟩

theorem Ready.exact (g : Ready x p q a b) (h : Ready y p q true d) (t : Nat) :
    run x t sensor≠run y t sensor ↔ missing p q a b t := by
  have qn (j : Nat) : line p q true d j≠[] := by simp [ended]
  constructor
  · intro e
    apply Classical.byContradiction
    intro u
    apply e
    exact g.identical h t (fun j l => iff_of_false (fun z => u ⟨_,l,z⟩) (qn j))
  rintro ⟨j,rfl,v⟩
  rw [(g.high j).mpr v]
  exact fun e => qn j ((h.high j).mp e.symm)

theorem Ready.quiet (h : Ready x p q true b) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(h.alarm t).1,(h.alarm t).2,and_self]
  simp [signal,ended]

theorem Ready.first (h : Ready x p q false b) :
    let t := tick (boundary p q b)+952
    found x t ∧ detector.fires (run x t) ∧
      ∀s,s<t → ¬found x s ∧ ¬detector.fires (run x s) := by
  dsimp only
  rw [(h.alarm _).1,(h.alarm _).2]
  have a : signal p q false b (tick (boundary p q b)+952) :=
    ⟨_,rfl,(ended _ _ _ _ _).mpr ⟨rfl,by omega⟩⟩
  refine ⟨a,a,fun s l => ?_⟩
  rw [(h.alarm _).1,(h.alarm _).2,and_self]
  rintro ⟨j,rfl,q⟩
  have w := ((ended _ _ _ _ _).mp q).2
  unfold tick at l
  omega

end Rule30.CyclicScan.Horn
