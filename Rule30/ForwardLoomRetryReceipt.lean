import Rule30.ForwardLoomRetry

/-! Three plots of the same physical protocol. The sender's four
cells are sampled on each return. At the sensor, a low followed
eight ticks later by a high identifies an open receiver. A further
sample distinguishes a delivered packet from an open but idle turn. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly (Phase cost data width)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)

def packet (x : Row) := x 4=false ∧ x 5=true ∧ x 6=true ∧ x 7=false

def accepts (x : Row) (k : Nat) :=
  packet (run x (stride*k)) ∧ run x (stride*k+952) sensor=false

def dates (d : Nat) (p : Gate) (i : Mode) (t : Nat) :=
  ∃k,t=stride*k+952 ∧ p k=true ∧ line source (seed d i) (5*k)=[]

variable {x y : Row} {d : Nat} {p : Gate} {i j : Mode}

theorem Loaded.after (g : Loaded x d p i) (k : Nat) :
    Aligned (run x (stride*k)) (plan d p) (7*k) (code (track d i k)) := by
  have q := Aligned.after g (7*k)
  rwa [orbit,period,Nat.zero_add,computed,
    show 12287*(7*k)=stride*k by unfold stride;omega] at q

theorem Loaded.queue (g : Loaded x d p i) (k : Nat) (m : Mode)
    (q : shows (run x (stride*k)) (code m)) :
    tape d (k%span d) m=line source (seed d i) (5*k) := by
  rw [observed (g.after k),Bobbin.unique] at q
  rw [q,exact]

theorem signal {f : Feed} {n : Nat} (g : Aligned x f n (code i)) :
    packet x ↔ i=.e := by
  have h (r : Nat) (l : r≤7) : x ↑r=(data (code i)).testBit r := by
    have w : 8≤width (code i) := by cases i <;> decide
    simpa using (g.word r (by omega)).symm
  unfold packet
  rw [show x 4=_ from h 4 (by decide),show x 5=_ from h 5 (by decide),
    show x 6=_ from h 6 (by decide),show x 7=_ from h 7 (by decide)]
  cases i <;> decide

theorem Loaded.sends (g : Loaded x d p i) (k : Nat) :
    packet (run x (stride*k)) ↔ line source (seed d i) (5*k)=[] := by
  rw [signal (g.after k),vacant]

theorem Loaded.windows (g : Loaded x d p i) (k t : Nat) (l : t≤9500) :
    run x (stride*k+952+t) sensor=heard (links (p k) (op d k) 0) (code (track d i k)) t := by
  rw [show stride*k+952=anchor (7*k) by unfold stride anchor period;omega,
      Aligned.hears g _ _ l,probe,computed]

theorem Loaded.gate (g : Loaded x d p i) (k : Nat) :
    run x (stride*k+952) sensor=(!p k) ∧ run x (stride*k+960) sensor=p k := by
  rw [show stride*k+960=stride*k+952+8 by omega,
    ←Nat.add_zero (stride*k+952),g.windows k 0 (by decide),Nat.add_zero,g.windows k 8 (by decide)]
  cases p k <;> cases op d k <;> simp only [heard,show ¬(0:Nat)=486 by decide,
      show ¬(8:Nat)=486 by decide,and_false,if_false] <;> decide +kernel

theorem Loaded.level (g : Loaded x d p i) (k : Nat) :
    run x (stride*k+1438) sensor=(p k && decide (track d i k≠.e)) := by
  rw [show stride*k+1438=stride*k+952+486 by omega,g.windows k 486 (by decide),
      heard,←probe]
  simp only [enabled,eq_self,and_true]
  rw [probe]
  cases p k
  · cases op d k <;> simp only [Bool.false_eq_true,false_and,if_false,Bool.false_and] <;> decide +kernel
  rw [openGate]
  cases track d i k <;> decide +kernel

theorem Loaded.receipt (g : Loaded x d p i) (k : Nat) :
    accepts x k ↔ p k=true ∧ line source (seed d i) (5*k)=[] := by
  simp [accepts,g.sends,(g.gate k).1,and_comm]

theorem Loaded.alarm (g : Loaded x d p i) (t : Nat) :
    (found x t ↔ dates d p i t) ∧ (detector.fires (run x t) ↔ dates d p i t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨n,rfl,a⟩
    obtain ⟨k,rfl,u,h⟩ := (activeAt d p i n).mp a
    exact ⟨k,by unfold anchor period stride;omega,u,(vacant _ _ _).mpr h⟩
  rintro ⟨k,rfl,u,h⟩
  exact ⟨7*k,by unfold anchor period stride;omega,
    (activeAt d p i _).mpr ⟨k,rfl,u,(vacant _ _ _).mp h⟩⟩

theorem Loaded.connected (g : Loaded x d p i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=stride*k+952 ∧ accepts x k := by
  simp only [(g.alarm t).2,dates,g.receipt]

theorem Loaded.live (g : Loaded x d p i) (u : Live i) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨k,_,_,h⟩
  exact persistent u _ _ h

theorem Loaded.trigger (g : Loaded x d p .w) (t : Nat) :
    (found x t ↔ ∃k,t=stride*k+952 ∧ p k=true ∧ halt d≤k) ∧
    (detector.fires (run x t) ↔ ∃k,t=stride*k+952 ∧ p k=true ∧ halt d≤k) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  simp only [dates,vacant,terminal]

end Rule30.ForwardLoom.Retry
