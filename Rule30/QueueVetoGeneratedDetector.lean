import Rule30.QueueVetoGeneratedReturn

/-! A single spatial word read at every tick. An occurrence
forces a second contact 41 sites west after 129 steps, imposing
a finite exclusion test on all earlier possible aliases. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Packet

def stamp := lay 0 11 0xadb
def Match (x : Row) := ∀ i : Int, -170≤i → i≤16 → x i=stamp i

def detector : Detector where
  start := -170
  pattern := List.ofFn fun i : Fin 187 => stamp (-170+↑i.val)
  nonempty := by decide

variable {x : Row}

theorem tested : detector.fires x ↔ Match x := by
  unfold Detector.fires
  constructor
  · intro h i lo hi
    have z := h ⟨(i+170).toNat,by simp only [detector,List.length_ofFn];omega⟩
    simp only [detector,List.get_eq_getElem,List.getElem_ofFn] at z
    rwa [show -170+↑(i+170).toNat=i by omega] at z
  intro h i
  have l : i.val<187 := by simpa only [detector,List.length_ofFn] using i.isLt
  simp only [detector,List.get_eq_getElem,List.getElem_ofFn]
  exact h _ (by omega) (by omega)

theorem captured (p : Queue.Tower.Sentry.Canal.Pulse x 0) : Match x := by
  intro i lo hi
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
    rw [stamp,p.1,lower]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0+1+↑j := ⟨(i-1).toNat,by omega⟩
  exact (p.2 j (by omega)).symm.trans (Queue.Tower.Sentry.Canal.upper ..).symm

theorem Match.now (h : Match x) : hit x 0 := by
  rw [hit,h 0 (by decide) (by decide),h _ (by decide) (by decide)]
  exact ⟨(lower 0 11 0xadb).current,Queue.Tower.Sentry.Canal.top ..⟩

theorem Match.later (h : Match x) : hit (run x 129) (-41) := by
  let y : Row := fun i => if i< -170 then stamp i else x i
  have eq (i : Int) (hi : i≤16) : y i=stamp i := by
    dsimp only [y]
    split
    · rfl
    exact h _ (by omega) hi
  have p : Queue.Tower.Sentry.Canal.Pulse y 0 := by
    constructor
    · intro i
      rw [eq _ (by omega),stamp,lower]
    intro i l
    rw [eq _ (by omega),stamp,Queue.Tower.Sentry.Canal.upper]
  have r (i : Int) (l : -41≤i) : run x 129 i=run y 129 i :=
    light_cone (fun j a _ => by dsimp only [y];rw [if_neg (by omega)])
  rw [hit,r _ (by decide),r _ (by decide)]
  exact p.transfer.2.now

end Rule30.QueueVeto.Generated
