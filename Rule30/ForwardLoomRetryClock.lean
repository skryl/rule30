import Rule30.ForwardLoomRetryReceipt

/-! A periodic independent receiver schedule supplies an all-time
reference trace at a fixed site, with an exact missing high at each
successful delivery. The same final periodic exteriors suffice for
every initial mode. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)

def Loop (p : Gate) (n : Nat) := 0<n ∧ ∀k,p (k+n)=p k

def missing (d : Nat) (p : Gate) (i : Mode) (t : Nat) :=
  ∃k,t=stride*k+1438 ∧ p k=true ∧ line source (seed d i) (5*k)=[]

variable {x y : Row} {d n : Nat} {p : Gate} {i j : Mode}

theorem Loop.multiple (a : Loop p n) (k m : Nat) : p (k+n*m)=p k := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,a.2,ih]

theorem Loop.repeats (a : Loop p n) (d : Nat) :
    Repeats (plan d p) 0 (7*(span d*n)) := by
  have l : 0<span d*n := Nat.mul_pos (by unfold span;omega) a.1
  refine ⟨by omega,fun k _ => ?_⟩
  rw [plan,plan,show (k+7*(span d*n))/7=k/7+span d*n by omega,
    show (k+7*(span d*n))%7=k%7 by omega,op,op,Nat.add_mul_mod_self_left,
    Nat.mul_comm (span d) n,a.multiple]

theorem Loop.common (a : Loop p n) (d : Nat) :
    ∃e : Encoding,∀i : Mode,Loaded (e.row (List.replicate (code i).val false)) d p i := by
  obtain ⟨w,b,q,_,g⟩ := recurring (a.repeats d)
  refine ⟨install (plan d p) w b q,fun i => ?_⟩
  have z := g (List.replicate (code i).val false)
  rwa [reads] at z

theorem Loaded.loss (g : Loaded x d p i) (h : Loaded y d p j) (u : Live j) (t : Nat) :
    run x t sensor≠run y t sensor ↔ missing d p i t := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro l
    apply a
    apply Aligned.trace g h
    intro m z
    rw [activeAt,activeAt]
    apply iff_of_false
    · rintro ⟨k,rfl,c,e⟩
      exact l ⟨k,by unfold stride;unfold period at z;omega,c,(vacant _ _ _).mpr e⟩
    rintro ⟨k,_,_,e⟩
    exact (Bobbin.live u d k).ne e
  rintro ⟨k,rfl,c,a⟩
  rw [g.level,h.level,c,(vacant _ _ _).mp a,decide_eq_true (Bobbin.live u d k).ne]
  decide

theorem Loaded.lap (g : Loaded x d p i) (a : Loop p n) :
    Loaded (run x (stride*(span d*n))) d p (track d i (span d*n)) := by
  have q := g.after (span d*n)
  have e : supply (plan d p) (7*(span d*n))=supply (plan d p) 0 := by
    simpa using (a.repeats d).same
  rw [Aligned,e] at q
  exact q

theorem Loaded.periodic (g : Loaded x d p i) (u : Live i) (a : Loop p n) (t : Nat) :
    run x (stride*(span d*n)+t) sensor=run x t sensor := by
  rw [run_add]
  apply Decidable.byContradiction
  intro e
  obtain ⟨k,_,_,z⟩ := ((g.lap a).loss g u t).mp e
  exact persistent (Bobbin.live u d _) _ _ z

theorem Loaded.heartbeat (g : Loaded x d p i) (h : Loaded y d p j) (u : Live j)
    (t : Nat) : detector.fires (run x t) ↔ run x (t+486) sensor≠run y (t+486) sensor := by
  rw [(g.alarm t).2,g.loss h u]
  unfold dates missing
  simp only [show ∀k,t+486=stride*k+1438 ↔ t=stride*k+952 from by intro k;omega]

end Rule30.ForwardLoom.Retry
