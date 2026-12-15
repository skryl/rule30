import Rule30.CopperVeto

/-! The flag slot contrasts a one pop with a zero pop under
the same program. Then specialize to a genuine first mark and
write the probe in absolute space and ordinary Rule 30 time. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel limit)
open Siren (flag encode)
open Ruler (frame)
open CTS (Program initial)
open Plan (Target)

theorem slot (a : Program) (j : Nat) (u : Word) (m : Nat) (b : Bool)
    (g : a.rules (Queue.phase a j)=flag) :
    let q := Queue.panel a
    let start := Queue.install a j (b::u)
    let z := q.after start (Queue.cost a j b u)
    let x := q.after z (standby (j+3) u m)
    let k := limit (j+3) u+2
    x (q.tap k)=(!b) ∧ run x (lag q k) (site q k)=b ∧
      (pair x q.source (q.distance k/2) ↔ b=true) := by
  dsimp only
  rw [Queue.result]
  have p : Queue.production a j b=(if b then flag else encode []) := by
    cases b
    · rfl
    exact g
  rw [p]
  exact (decision (Queue.panel a) (j+3) u m [] b).2

def Signal (q : Panel) (x : Row) (t j : Nat) (u : Word) (m : Nat) :=
  let s := t+q.P*standby j u m
  let k := limit j u+2
  let r := q.tap k
  q.touch (frame x s) (ceiling j u m) ∧
    run x s (r+↑s)=false ∧
    run x (s+lag q k) (site q k+↑s)=true ∧
    ∀ i, 2*i<m+8 → run x (s+i) (r-↑i+↑s)=false

theorem physical (x : Row) (s i : Nat) (r : Int) :
    run x (s+i) (r+↑s)=run (frame x s) i r := by
  have e := congrFun (Ruler.add x s i) (r-↑i)
  unfold frame at e
  rw [show r-↑i+↑(s+i)=r+↑s by omega,show r-↑i+↑i=r by omega] at e
  exact e

theorem signal (q : Panel) (x : Row) (t j : Nat) (u : Word) (m : Nat)
    (h : frame x t=q.deck j (u++flag)) : Signal q x t j u m := by
  let s := t+q.P*standby j u m
  have e : frame x s=trial q j u m flag := by
    rw [show s=t+q.P*standby j u m from rfl,Ruler.add,h]
    rfl
  have d := (decision q j u m [] true).2
  refine ⟨e.symm ▸ lit q j u m,?_,?_,?_⟩
  · change frame x s _=false
    rw [e]
    exact d.1
  · rw [physical,e]
    exact d.2.1
  intro i z
  rw [physical,e]
  exact (veto q j u m [] i z).1

theorem actual (p : Target) (w : Word) (i : Nat)
    (h : Siren.First p (initial p.prog w) i) :
    let a := (Siren.target p).prog
    let q := Queue.panel a
    let x := Siren.input p w
    ∃ t j v n, Siren.Visit a x (4*i) t ∧
      Siren.Write a (frame x t) j (false::false::false::encode v) n ∧
      Siren.Visit a x (4*i+1) (t+q.P*n) ∧
      ∀ m, Signal q x (t+q.P*n) (j+3) (false::false::false::encode v) m := by
  obtain ⟨t,j,v,n,g,d,r⟩ := Siren.actual p w i h
  refine ⟨t,j,v,n,g,d,r,fun m => signal _ _ _ _ _ _ ?_⟩
  rw [Ruler.add]
  exact d.2.2.2.2.2.1

end Rule30.Copper
