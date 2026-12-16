import Rule30.ForwardLoomBobbinWire

/-! The register returns to its original eleven sites on every
block. A single site has the same periodic trace on all live runs.
Each empty block removes one high and starts both fixed alarms. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)

def dates (d : Nat) (i : Mode) (t : Nat) :=
  ∃k,t=stride*k+952 ∧ line source (seed d i) (5*k)=[]
def missing (d : Nat) (i : Mode) (t : Nat) :=
  ∃k,t=stride*k+1438 ∧ line source (seed d i) (5*k)=[]

variable {x y : Row} {d : Nat} {i j : Mode}

theorem vacant (d : Nat) (i : Mode) (k : Nat) :
    line source (seed d i) (5*k)=[] ↔ track d i k=.e := empty d i k 0

theorem Ready.after (g : Ready x d i) (k : Nat) :
    Aligned (run x (stride*k)) (feed d) (7*k) (code (track d i k)) := by
  have q := Aligned.after g (7*k)
  rwa [orbit,period,Nat.zero_add,computed,
    show 12287*(7*k)=stride*k by unfold stride;omega] at q

theorem Ready.register (g : Ready x d i) (k : Nat) (m : Mode) :
    shows (run x (stride*k)) (code m) ↔ m=track d i k := by
  rw [observed (g.after k),unique]

theorem Ready.queue (g : Ready x d i) (k : Nat) (m : Mode)
    (q : shows (run x (stride*k)) (code m)) :
    tape d (k%span d) m=line source (seed d i) (5*k) := by
  rw [(g.register k m).mp q,exact]

theorem Ready.lap (g : Ready x d i) :
    Ready (run x (stride*span d)) d (cycle i) := by
  have q := g.after (span d)
  have e : supply (feed d) (7*span d)=supply (feed d) 0 := by simpa using (repeats d).same
  rw [edge,Aligned,e] at q
  exact q

theorem Ready.alarm (g : Ready x d i) (t : Nat) :
    (found x t ↔ dates d i t) ∧ (detector.fires (run x t) ↔ dates d i t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨n,rfl,a⟩
    obtain ⟨k,rfl,h⟩ := (activeAt d i n).mp a
    exact ⟨k,by unfold anchor period stride;omega,(vacant _ _ _).mpr h⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨7*k,by unfold anchor period stride;omega,
    (activeAt d i _).mpr ⟨k,rfl,(vacant _ _ _).mp h⟩⟩

theorem Ready.live (g : Ready x d i) (u : Live i) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨k,_,h⟩
  exact persistent u _ _ h

theorem Ready.level (g : Ready x d i) (k : Nat) :
    run x (stride*k+1438) sensor=decide (track d i k≠.e) := by
  have e : active (feed d (7*k)) (state (feed d) 0 (code i) (7*k)) ↔ track d i k=.e := by
    rw [probe,computed,mark]
    exact unique _ .e
  rw [show stride*k+1438=anchor (7*k)+486 by unfold stride anchor period;omega,
      Aligned.hears g _ _ (by decide),heard]
  have h : HiddenTile.Holly.cost (feed d (7*k)).pre=5 := by rw [probe];rfl
  rw [h,show rhythm 5 486=true by decide]
  by_cases l : track d i k=.e
  · rw [if_pos ⟨e.mpr l,rfl⟩,l];decide
  rw [if_neg (fun a => l (e.mp a.1)),decide_eq_true l]

theorem Ready.loss (g : Ready x d i) (h : Ready y d j) (u : Live j) (t : Nat) :
    run x t sensor≠run y t sensor ↔ missing d i t := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro l
    apply a
    apply Aligned.trace g h
    intro n z
    rw [activeAt,activeAt]
    apply iff_of_false
    · rintro ⟨k,rfl,e⟩
      exact l ⟨k,by unfold stride;unfold period at z;omega,(vacant _ _ _).mpr e⟩
    rintro ⟨k,_,e⟩
    exact (Bobbin.live u d k).ne e
  rintro ⟨k,rfl,a⟩
  rw [g.level,h.level,(vacant _ _ _).mp a,decide_eq_true (Bobbin.live u d k).ne]
  decide

theorem Ready.periodic (g : Ready x d i) (u : Live i) (t : Nat) :
    run x (stride*span d+t) sensor=run x t sensor := by
  rw [run_add]
  apply Decidable.byContradiction
  intro e
  obtain ⟨k,_,z⟩ := (g.lap.loss g u t).mp e
  exact persistent (liveCycle u) _ _ z

theorem Ready.trigger (g : Ready x d .w) (t : Nat) :
    (found x t ↔ ∃k,halt d≤k ∧ t=stride*k+952) ∧
    (detector.fires (run x t) ↔ ∃k,halt d≤k ∧ t=stride*k+952) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  simp only [dates,vacant,terminal,and_comm]

end Rule30.ForwardLoom.Bobbin
