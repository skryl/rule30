import Rule30.CompassBellCrestTempoFieldCarryClaveQueue

/-! The exact mark is at phase five of a generated command. Every earlier write and every unmarked command is safe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


theorem heads (w : Word) (j i : Nat) (l : i<8) :
    let x := go (begin w) (turn w j+i)
    x.phase.val=i ∧ x.tape.head?=(command (symbol w j))[i]? := by
  dsimp only
  rw [plus,leads]
  have g := head 0 (command (symbol w j)) ((queue w j).tail.flatMap command) i l
  rwa [Nat.zero_add,Nat.mod_eq_of_lt l] at g

theorem test (w : Word) (j i : Nat) (l : i<8) :
    marked (go (begin w) (turn w j+i)) ↔ i=5 ∧ symbol w j=true := by
  obtain ⟨a,b⟩ := heads w j i l
  rw [marked,a,b]
  apply and_congr_right
  intro q
  rw [q]
  simp [command]

theorem occurrence (w : Word) (t : Nat) :
    marked (go (begin w) t) ↔ ∃j,t=turn w j+5 ∧ symbol w j=true := by
  constructor
  · intro g
    have l := Nat.le_of_not_gt (fun h => (opened w).2 t h g)
    let j := (t-makes w)/8
    let i := (t-makes w)%8
    have e : t=turn w j+i := by unfold turn j i;omega
    rw [e,test w j i (by unfold i;omega)] at g
    exact ⟨j,by omega,g.2⟩
  rintro ⟨j,rfl,g⟩
  exact (test _ _ _ (by decide)).mpr ⟨rfl,g⟩

theorem length (w : Word) (j : Nat) :
    (go (begin w) (turn w j)).tape.length=8*(w.length+1+j) := by
  have a (u : Word) : (u.flatMap command).length=8*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.flatMap_cons,List.length_append,ih,show (command b).length=8 by rfl,
        List.length_cons]
      omega
  rw [enters]
  exact (a _).trans (by rw [size])

def Earlier (w : Word) (j : Nat) := ∀i,i<j → symbol w i=false
def First (w : Word) (j : Nat) := Earlier w j ∧ symbol w j=true

theorem firstMark (w : Word) (j : Nat) :
    First w j ↔ marked (go (begin w) (turn w j+5)) ∧
       ∀t,t<turn w j+5 → ¬marked (go (begin w) t) := by
  constructor
  · rintro ⟨p,q⟩
    refine ⟨(test _ _ _ (by decide)).mpr ⟨rfl,q⟩,?_⟩
    intro t l g
    obtain ⟨i,rfl,c⟩ := (occurrence _ _).mp g
    rw [p i (by unfold turn at l;omega)] at c;contradiction
  rintro ⟨h,g⟩
  refine ⟨?_,((test _ _ _ (by decide)).mp h).2⟩
  intro i l
  cases b : symbol w i
  · rfl
  exact False.elim (g _ (by unfold turn;omega) ((test w i 5 (by decide)).mpr ⟨rfl,b⟩))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
