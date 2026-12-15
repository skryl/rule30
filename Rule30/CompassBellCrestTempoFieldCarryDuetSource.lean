import Rule30.CompassBellCrestTempoFieldCarryDuetDigits

/-! The tail following the last pair is exactly the productive 100 tail of
Chime. Every real turn therefore reads two live commands of one tag program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def tape (w : Pairs) : Word := (List.range (6*w.length)).map (wire (west w) (east w))
def entry (w : Word) := Chime.start (tape (data w))
def row (w : Word) := install (west (data w)) (east (data w))

theorem length (w : Pairs) : (tape w).length=6*w.length := by simp [tape]

theorem menu (w : Pairs) : Chime.menu (tape w)=wire (west w) (east w) := by
  funext k
  by_cases l : k<6*w.length
  · rw [Chime.earlyMenu _ _ (by rw [length];exact l),Recur.Tag.menu,Recur.Tag.head,
      List.head?_drop,List.getElem?_eq_getElem (by rw [length];exact l)]
    simp only [tape,
      List.getElem_map,List.getElem_range]
    rfl
  rw [Chime.tailMenu _ _ (by rw [length];omega),length,Chime.tick,
    show (k-6*w.length)%3=k%3 by omega,wire]
  split
  · rfl
  have p : w.length≤k/6 := by omega
  split <;> simp [west,east,get,List.getElem?_eq_none p,show ¬k%3=0 by omega]

theorem loaded (w : Word) : row w=Choral.seed (tape (data w)) := by
  rw [row,install,Choral.seed,menu]

theorem known (w : Word) :
    Rotor.Front.Pulse.eventuallyRepeats (row w) ∧ ∀i>1,row w i=false := by
  rw [loaded]
  exact Choral.known _

theorem visits (w : Word) (k : Nat) :
    let a := Chime.go (entry w) (Chime.date (tape (data w)) k)
    let b := Chime.go (entry w) (Chime.date (tape (data w)) k+1)
    let x := run (row w) (period*k+8614)
    let y := run (row w) (Choral.second (row w) k)
    a.tape.head?=some (!x (-8577)) ∧ b.tape.head?=some (!y (-8585)) ∧
      b.phase.val=a.phase.val+1 ∧
      Contacts x (-8614) (!x (-8577)) (!y (-8585)) ∧
      (Chime.target.marked b ↔ Choral.raw (row w) k=true) := by
  let z := tape (data w)
  obtain ⟨p,q⟩ := Choral.loaded z
  have g := p.facts k
  dsimp only at g
  rw [q] at g
  obtain ⟨a,b,c,d⟩ := Chime.consecutive z k
  dsimp only [entry]
  rw [loaded,g.2.1,g.2.2.2.2.1,Bool.not_not,Bool.not_not]
  exact ⟨b,d,by rw [a,c],g.1,(Choral.marked z k).symm⟩

theorem source (w : Word) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔
      Halts CTS.next Chime.target.marked (entry w) := by
  rw [meaning,←rawIff,entry,←Chime.detects]
  change (∃k,Choral.raw (row w) k=true) ↔ _
  simp only [loaded,Choral.sameReports,Chime.completes,Choral.marked,Chime.sample]
  constructor
  · rintro ⟨k,g⟩
    exact ⟨_,k,rfl,g⟩
  rintro ⟨_,k,_,g⟩
  exact ⟨k,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
