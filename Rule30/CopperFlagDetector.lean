import Rule30.CopperFlagReturn

/-! Use the same packet with three protected links in the western prefix.
A counterfeit would necessarily reproduce the third downstream hit. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
open QueueVeto.Generated (stamp)

def Match (x : Row) := ∀ i : Int, -510≤i → i≤16 → x i=stamp i

def sized (m : Nat) : Detector where
  start := -↑m
  pattern := List.ofFn fun i : Fin (17+m) => stamp (-↑m+↑i.val)
  nonempty := by
    intro h
    have e := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at e
    omega

def detector := sized 510
variable {x : Row}

private theorem sizedTest (m : Nat) :
    (sized m).fires x ↔ ∀ i : Int, -↑m≤i → i≤16 → x i=stamp i := by
  unfold Detector.fires
  constructor
  · intro h i lo hi
    have z := h ⟨(i+↑m).toNat,by simp only [sized,List.length_ofFn];omega⟩
    simp only [sized,List.get_eq_getElem,List.getElem_ofFn] at z
    rwa [show -↑m+↑(i+↑m).toNat=i by omega] at z
  intro h i
  have l : i.val<17+m := by simpa only [sized,List.length_ofFn] using i.isLt
  simp only [sized,List.get_eq_getElem,List.getElem_ofFn]
  exact h _ (by omega) (by omega)

theorem tested : detector.fires x ↔ Match x := sizedTest 510

theorem captured (p : Queue.Tower.Sentry.Canal.Pulse x 0) : Match x := by
  intro i lo hi
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
    rw [stamp,p.1,Queue.Tower.Sentry.Canal.lower]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0+1+↑j := ⟨(i-1).toNat,by omega⟩
  exact (p.2 j (by omega)).symm.trans (Queue.Tower.Sentry.Canal.upper ..).symm

theorem Match.now (h : Match x) : hit x 0 := by
  rw [hit,h 0 (by decide) (by decide),h _ (by decide) (by decide)]
  exact ⟨(Queue.Tower.Sentry.Canal.lower 0 11 0xadb).current,Queue.Tower.Sentry.Canal.top ..⟩

theorem Match.later (h : Match x) : hit (run x 387) (-123) := by
  let y : Row := fun i => if i< -510 then stamp i else x i
  have eq (i : Int) (hi : i≤16) : y i=stamp i := by
    dsimp only [y]
    split
    · rfl
    exact h _ (by omega) hi
  have p : Queue.Tower.Sentry.Canal.Pulse y 0 := by
    constructor
    · intro i
      rw [eq _ (by omega),stamp,Queue.Tower.Sentry.Canal.lower]
    intro i l
    rw [eq _ (by omega),stamp,Queue.Tower.Sentry.Canal.upper]
  have r (i : Int) (l : -123≤i) : run x 387 i=run y 387 i :=
    light_cone (fun j a _ => by dsimp only [y];rw [if_neg (by omega)])
  rw [hit,r _ (by decide),r _ (by decide)]
  exact (p.arrival 3).1.1

end Rule30.Copper.Flag
