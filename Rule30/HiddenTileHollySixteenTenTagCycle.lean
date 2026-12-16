import Rule30.HiddenTileHollySixteenTenTagRead

/-! The three nonhalting inputs have identical complete traces.
Arrival at the empty queue removes one high every 13,263 ticks.
A common pair of periodic exteriors serves all ten tapes. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag
open Ivy.Fifo (Word line)
open Fir (view)
open Count (anchor found)
open Routing.Op (LeftEq)

def stops (i : State) := i≠3 ∧ i≠5 ∧ i≠6
def deadline (i : State) : Nat := [0,1,2,0,1,0,0,5,5,2][i.val]!
def label (w : Word) : State := ((List.finRange 10).find? fun i => tape i == w).getD 0

theorem identifies (i : State) : label (tape i)=i := by decide +revert +kernel

theorem cycle (i : State) (n : Nat) (h : 5≤n) : position i (n+3)=position i n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => exact (by decide +kernel : ∀v : State,position v 8=position v 5) i
  | succ m ih =>
    rw [show 5+m.succ+3=(5+m+3)+1 by omega,show 5+m.succ=5+m+1 by omega]
    change move (5+m+3) (position i (5+m+3))=move (5+m) (position i (5+m))
    rw [ih,move,move,Nat.add_mod_right]

theorem classification (i : State) (n : Nat) :
    reaches i n=[] ↔ stops i ∧ deadline i≤n := by
  rw [←empty]
  have tab : ∀v : State,∀u : Fin 8,position v u.val=0 ↔
      (v≠3 ∧ v≠5 ∧ v≠6) ∧ deadline v≤u.val := by decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n<8
    · exact tab i ⟨n,a⟩
    have b : deadline i≤5 := (by decide +kernel : ∀v : State,deadline v≤5) i
    have e : position i (n-3)=0 ↔ stops i ∧ deadline i≤n-3 := ih (n-3) (by omega)
    rw [show n=n-3+3 by omega,cycle i _ (by omega),e]
    simp only [show deadline i≤n-3 by omega,show deadline i≤n-3+3 by omega]

theorem sameTrace {x y : Row} {i j : State} (g : Present x (supply 0) i)
    (h : Present y (supply 0) j) (a : ¬stops i) (b : ¬stops j) (t : Nat) :
    run x t sensor=run y t sensor := by
  apply Decidable.byContradiction
  intro d
  obtain ⟨k,_,e⟩ := (trace g h t).mp d
  rw [classification,ne_eq,classification] at e
  simp [a,b] at e

theorem idleRepeats {x : Row} {i : State} (g : Present x (supply 0) i)
    (a : ¬stops i) (t : Nat) :
    run x (period*3+t) sensor=run x t sensor := by
  have h := running g 3
  rw [show (3:Nat)=0+3 by rfl,repeats] at h
  have b : ¬stops (position i 3) := by
    have z : ∀v : State,¬(v≠3 ∧ v≠5 ∧ v≠6) →
        ¬(position v 3≠3 ∧ position v 3≠5 ∧ position v 3≠6) := by decide +kernel
    exact z i a
  rw [run_add]
  exact sameTrace h g b a t

theorem written (n : Nat) :
    position 5 (3*n)=5 ∧ position 5 (3*n+1)=9 ∧ position 5 (3*n+2)=1 := by
  have a : position 5 (3*n)=5 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,position,position,position,ih]
      simp only [move,show 3*n%3=0 by omega,show (3*n+1)%3=1 by omega,
        show (3*n+2)%3=2 by omega]
      rfl
  refine ⟨a,?_⟩
  rw [position,position,position,a]
  simp only [move,show 3*n%3=0 by omega,show (3*n+1)%3=1 by omega]
  decide

theorem reread {x : Row} (g : Present x (supply 0) 5) (n : Nat) :
    reaches 5 (3*n+2)=[true] ∧ reaches 5 (3*(n+1))=[false,true,true] ∧
    run x (period*(3*(n+1))+44) (-12)=false ∧
    run x (period*(3*(n+1)+1)+44) (-12)=true ∧
    run x (period*(3*(n+1)+2)+44) (-12)=true := by
  have e (k : Nat) : run x (period*k+44) (-12)=expected (tape (position 5 k)) 0 false := by
    rw [(correct 5 k).2]
    exact read g k 0 false
  rw [←(correct 5 _).2,←(correct 5 _).2,e,e,e,(written n).2.2,
    (written (n+1)).1,(written (n+1)).2.1,(written (n+1)).2.2]
  decide

theorem signalStops {x : Row} {i : State} (g : Present x (supply 0) i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ stops i ∧ deadline i≤k := by
  simp only [decode g,classification]

theorem recurring :
    ∃a p,∃l : 0<p,a+p≤limit (period*3) (period*3) ∧
      ∀i : State,Present ((install (supply 0) (key ∘ label) a p l).row (tape i)) (supply 0) i := by
  have g := running (loaded (supply 0) 0) 3
  rw [show (3:Nat)=0+3 by rfl,repeats] at g
  have h : LeftEq (view (run (place (supply 0) (key 0)) (period*3))
      (↑(period*3:Nat)-↑(period*3:Nat))) (supply 0) := by
    rw [Int.sub_self]
    intro j l
    rw [view,Int.zero_add]
    exact g.base _ l
  obtain ⟨a,p,l,u,e⟩ := repeating (by decide) (by omega) h
  refine ⟨a,p,l,u,fun i => ?_⟩
  have z := installedPatch (key ∘ label) l e (tape i)
  rw [Function.comp_apply,identifies] at z
  exact z

theorem onExteriors : ∃e : Encoding,∀i : State,
    Present (e.row (tape i)) (supply 0) i ∧
    ((∃t,found (e.row (tape i)) t) ↔ ∃k,line source (tape i) k=[]) := by
  obtain ⟨a,p,l,_,g⟩ := recurring
  exact ⟨install (supply 0) (key ∘ label) a p l,fun i => ⟨g i,appears (g i)⟩⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag
