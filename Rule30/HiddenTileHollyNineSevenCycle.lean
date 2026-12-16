import Rule30.HiddenTileHollyNineSevenAlarm

/-! Four inputs execute a 28-step source cycle. Site -869 has
a seven-step period throughout all those runs. The other five
inputs have finite, exactly predicted times of first loss. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Seven

open Ivy.Fifo (Word line cursor)
open Atlas (Fits)

def seed (i : Phase) : Word := entry 0 i
def limit (i : Phase) : Nat := [3,5,8,8,0,5,7,8,8][i.val]!
def next (i : Phase) : Phase := [4,4,7,8,4,4,4,3,2][i.val]!

set_option maxHeartbeats 20000000
set_option maxRecDepth 4000

theorem valid (i : Phase) : Fits books (seed i) := by
  apply Atlas.closed catalogClosed
  decide +revert +kernel

theorem identified (i : Phase) : Atlas.label books (seed i) 0=i := by decide +revert +kernel

theorem afterRound (i : Phase) :
    line source (seed i) 7=seed (next i) ∧
    Atlas.label books (seed i) 7=next i ∧ (limit i=8 → limit (next i)=8) := by
  decide +revert +kernel

private theorem firstCycle : ∀i : Phase,∀k : Fin 28,
    line source (seed i) k.val=[] ↔ limit i<8 ∧ limit i≤k.val := by decide +kernel

theorem cycle (i : Phase) (l : limit i=8) (n : Nat) :
    line source (seed i) (28+n)=line source (seed i) n := by
  induction n with
  | zero =>
    exact (show ∀j : Phase,limit j=8 → line source (seed j) 28=seed j by decide +kernel) i l
  | succ n ih =>
    have e : cursor source (28+n)=cursor source n := by
      apply Fin.ext
      change (28+n)%7=n%7
      omega
    rw [←Nat.add_assoc,Ivy.Fifo.tick,Ivy.Fifo.tick,ih,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem classified (i : Phase) (n : Nat) :
    line source (seed i) n=[] ↔ limit i<8 ∧ limit i≤n := by
  have b : limit i≤8 := (by decide : ∀j : Phase,limit j≤8) _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n<28
    · exact firstCycle i ⟨n,z⟩
    by_cases l : limit i=8
    · have q := cycle i l (n-28)
      rw [show 28+(n-28)=n by omega] at q
      rw [q]
      apply iff_of_false _ (by omega)
      intro e
      have h := (ih (n-28) (by omega)).mp e
      omega
    have e := (ih (n-1) (by omega)).mpr ⟨by omega,by omega⟩
    rw [show n=n-1+1 by omega,Ivy.Fifo.tick,e]
    exact iff_of_true rfl ⟨by omega,by omega⟩

theorem runs (i : Phase) (h : limit i=8) (n : Nat) : line source (seed i) n≠[] := by
  rw [Ne,classified]
  omega

variable {x y : Row} {i j : Phase}

theorem Loaded.forward (g : Loaded x (seed i)) :
    Loaded (run x 258027) (seed (next i)) := by
  have a := Aligned.after g (3*7)
  have q : supply feed 21=supply feed 0 := repeats.same
  rw [computed (valid i),(afterRound i).2.1,Aligned,Nat.zero_add,
    show 3*7=21 by decide,q] at a
  rw [Loaded,identified]
  exact a

theorem Loaded.oscillates (g : Loaded x (seed i)) (l : limit i=8) (t : Nat) :
    run x (258027+t) sensor=run x t sensor := by
  rw [run_add]
  apply g.forward.trace (valid _) g (valid _)
  intro n _
  exact iff_of_false (runs _ ((afterRound _).2.2 l) n) (runs i l n)

theorem Loaded.losses (g : Loaded x (seed i)) (p : Loaded y (seed j))
    (l : limit j=8) (t : Nat) :
    run x t sensor≠run y t sensor ↔ ∃n,t=36861*n+1438 ∧ limit i<8 ∧ limit i≤n := by
  rw [g.difference (valid _) p (valid _) (runs j l),loss]
  simp only [classified]

theorem Loaded.first (g : Loaded x (seed i)) (l : limit i<8) (p : Loaded y (seed j))
    (u : limit j=8) :
    (∀t,t<36861*limit i+1438 → run x t sensor=run y t sensor) ∧
    run x (36861*limit i+1438) sensor=false ∧ run y (36861*limit i+1438) sensor=true := by
  refine ⟨?_,(g.high (valid _) _).mpr ((classified _ _).mpr ⟨l,by omega⟩),?_⟩
  · intro t e
    apply Decidable.byContradiction
    intro q
    obtain ⟨n,w,_,a⟩ := (g.losses p u t).mp q
    omega
  apply (show ∀b : Bool,b≠false → b=true by decide)
  exact fun z => runs j u _ ((p.high (valid _) _).mp z)

theorem fixed :
    ∃e : Encoding,∀i : Phase,∀t : Nat,
      (found (e.row (seed i)) t ↔ ∃n,t=36861*n+952 ∧ limit i<8 ∧ limit i≤n) ∧
      (detector.fires (run (e.row (seed i)) t) ↔ ∃n,t=36861*n+952 ∧ limit i<8 ∧ limit i≤n) := by
  obtain ⟨e,h⟩ := installAll
  refine ⟨e,fun i t => ?_⟩
  have q := (h (seed i)).alarm (valid _) t
  simpa only [alarm,classified] using q

end Rule30.HiddenTile.Holly.Home.Nine.Seven
