import Rule30.DoubleRelayBadgeCycle

/-! A live word returns in every three instructions. At any such return
change one generated cell. The first empty report is exactly six
source commands beyond the changed packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

namespace Cycle

def edit (k : Nat) := Badge.change book.program 1 (3*k)
def atEdit (k : Nat) := Serial.writeTime (3*(3*k))
def release (k : Nat) := Mealy.date (3*k+6)

theorem quiet (t : Nat) : ¬report none (book.probe 1) t := by
  rw [alarm];simp [life]

theorem generated (k : Nat) :
    (book.source 1 (3*k)).tape=[false,true] ∧
    (book.source 1 (3*k+1)).tape=[true] ∧
    (book.source 1 (3*k+2)).tape=[true,false] := by
  simp only [fun i => (book.tracks 1 i).1,live]
  dsimp only [book]
  rw [show 3*k%3=0 by omega,show (3*k+1)%3=1 by omega,show (3*k+2)%3=2 by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem pin (k : Nat) :
    let x := run (book.input 1) (atEdit k)
    (∀ j,flip x j≠x j ↔ j= -301) ∧ x (-301)=false ∧ flip x (-301)=true ∧
      run x 5903 7=false ∧ run (flip x) 5903 7=true := by
  have a := (book.execute 1).written (3*k)
  have l : book.state 1 (3*k)=pending false := live _
  rw [l,code,pendingAt] at a
  exact ⟨one _,a.raw,a.switch.raw,a.arrival.2.now 9 (by decide),
    a.switch.arrival.2.now 9 (by decide)⟩

theorem suffix (k : Nat) (b : Option Bool) (t : Nat) :
    report b (FiveRead.read (edit k)) t ↔
      ∃ i,t=Mealy.date i ∧
        (if i<3*k then (book.source 1 i).tape else (book.source 2 (i-3*k)).tape).head?=b := by
  have e : book.state 1 (3*k)=pending false := live _
  have u := restartEvents (book.execute 1) (book.execute 2) (sync k) e rfl b t
  change report b (FiveRead.read (edit k)) t ↔ _ at u
  rw [u]
  apply exists_congr
  intro i
  split <;> rw [book.heads,(book.tracks _ _).1]

theorem after (k t : Nat) :
    report none (FiveRead.read (edit k)) t ↔ ∃ i,t=Mealy.date i ∧ 3*k+6≤i := by
  rw [suffix]
  apply exists_congr
  intro i
  by_cases l : i<3*k
  · rw [if_pos l,(book.tracks _ _).1,live]
    have e : book.word i 1≠[] := fun h => absurd ((book.empty i 1).mp h) (by decide)
    simp [e,show ¬ 3*k+6≤i by omega]
  rw [if_neg l,(book.tracks _ _).1]
  have v : life 2=some 6 := rfl
  simp [book.empty,empty,v,show 6≤i-3*k ↔ 3*k+6≤i by omega]

theorem first (k : Nat) :
    report none (FiveRead.read (edit k)) (release k) ∧
      (∀ t,t<release k → ¬report none (FiveRead.read (edit k)) t) ∧
      release k=atEdit k+136726 := by
  simp only [after,release,atEdit,Mealy.date,Serial.writeTime]
  exact ⟨⟨_,rfl,by omega⟩,fun t l ⟨j,e,u⟩ => by omega,by omega⟩

end Cycle

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
