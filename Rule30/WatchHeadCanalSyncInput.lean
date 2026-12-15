import Rule30.WatchHeadCanalSyncSource

/-! Recover each bit from one original tape cell. The launcher
writes one toggle per positive input letter. The exterior
and the entire patch outside the data sites are fixed per length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Edge (detector)
open Age.Writes (prog goal)

def recover : Word → Word
  | _::b::v => b::recover v
  | _ => []

theorem inverse (w : Word) : recover (input w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change b::recover (input w)=_
    rw [ih]

def length (m : Nat) := (42-bottom m).toNat
def direct : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := bottom w.length+1
  data w := List.ofFn fun i : Fin (length w.length) =>
    board w (bottom w.length+1+↑i.val)

theorem install (w : Word) : direct.row w=board w := by
  funext i
  rw [Encoding.row]
  dsimp only [direct]
  by_cases h : i≤bottom w.length
  · rw [if_pos (by omega),wall_read]
    have p := bottomRow w (bottom w.length+1-i-1).toNat
    rw [show bottom w.length-↑(bottom w.length+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show bottom w.length+1+↑(i-(bottom w.length+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,length] at a
  have q : board w i=false := by
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=39+↑j := ⟨(i-39).toNat,by omega⟩
    rw [top]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 11<2^4)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [q]
  exact (show ∀ k : Nat, (⟨[false],by decide⟩:Period).read k=false by intro k;simp [Period.read]) _

def code := Grid.mapInput direct recover

theorem placed (w : Word) : code.row (input w)=board w := by
  rw [code,Grid.mapRow,inverse,install]

theorem exact (w : Word) :
    detector.eventually (code.row (input w)) ↔ Halts CTS.next goal.marked (source w) := by
  rw [placed,answers,←answer]
  rfl

theorem moving (w : Word) :
    detector.eventually (code.row (input w)) ↔ ∃ m,
      (sender w).RawReport (Fast.shape prog) 1 m 0 :=
  (exact w).trans ((sender w).rawObserver (p:=goal) (w:=input w) (loaded w) rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
