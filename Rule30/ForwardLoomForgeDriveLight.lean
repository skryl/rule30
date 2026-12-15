import Rule30.ForwardLoomForgeDrivePass
import Rule30.ForwardLoomForgeDriveValid

/-! Two fixed sensors distinguish an ordinary write, a reserved write
and an empty slot. The formulas cover every ordinary tick. -/
namespace Rule30.ForwardLoom.Forge.Drive

def Active (x : Row) (p : Int) :=
  valid.fires (atPort x p) ∨ alarm.fires (atPort x p)

def Token (w : Word) (c : Int) :=
  ∃i : Nat,c=↑w.length+↑i ∧ w[i]?=some true

def Ticket (w : Word) (p : Int) (t : Nat) :=
  ∃k : Nat,t=period*k+67 ∧ Token w (↑k-p)

variable {w : Word} (q : Unmarked w)

include q

theorem classes (c : Int) :
    (line w c=1 ↔ Token w c ∧ odd w.length=false) ∧
    (line w c=6 ↔ Token w c ∧ odd w.length=true) ∧
    line w c≠3 := by
  by_cases u : c<↑w.length ∨ c≥2*↑w.length
  · have h : ¬Token w c := by
      rintro ⟨i,r,g⟩
      obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g
      omega
    rw [away _ _ u]
    simp [h]
  let i := (c-↑w.length).toNat
  have l : i<w.length := by unfold i;omega
  have e : c=↑w.length+↑i := by unfold i;omega
  have g : Token w c ↔ w[i]=true := by
    constructor
    · rintro ⟨j,z,h⟩
      rwa [show j=i by omega,List.getElem?_eq_getElem l,Option.some.injEq] at h
    exact fun h => ⟨i,e,(List.getElem?_eq_getElem l).trans (by rw [h])⟩
  rw [g,e,loaded _ _ l]
  cases a : w[i]
  · unfold load
    split
    · simp [relay]
    cases slot i <;> simp [block]
  have m := q i ((List.getElem?_eq_getElem l).trans (by rw [a]))
  rcases (show w.length%2=0 ∨ w.length%2=1 by omega) with f|f <;>
    simp [load,late,odd,slot,block,relay,f,m]

theorem lights (p : Int) (t : Nat) :
    let x := atPort (run (board w) t) p
    (valid.fires x ↔ Ticket w p t ∧ odd w.length=false) ∧
    (alarm.fires x ↔ Ticket w p t ∧ odd w.length=true) := by
  dsimp only
  rw [board,ordinary,reports]
  constructor
  · simp only [(classes q _).1,Ticket,←and_assoc,exists_and_right]
  constructor
  · rintro ⟨k,u,r,h⟩
    rcases h with ⟨_,g⟩|⟨rfl,g⟩
    · exact False.elim ((classes q _).2.2 g)
    obtain ⟨l,f⟩ := (classes q _).2.1.mp g
    exact ⟨⟨k,r,l⟩,f⟩
  rintro ⟨⟨k,r,g⟩,f⟩
  exact ⟨k,67,r,.inr ⟨rfl,(classes q _).2.1.mpr ⟨g,f⟩⟩⟩

theorem ready (p : Int) (t : Nat) :
    Active (run (board w) t) p ↔ Ticket w p t := by
  obtain ⟨u,v⟩ := lights q p t
  rw [Active,u,v]
  cases odd w.length <;> simp

omit q in
theorem arriving (p : Nat) (t : Nat) :
    Ticket w p t ↔ ∃i,t=period*(w.length+p+i)+67 ∧ w[i]?=some true := by
  constructor
  · rintro ⟨k,rfl,i,e,h⟩
    exact ⟨i,by rw [show k=w.length+p+i by omega],h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨_,rfl,i,by omega,h⟩

omit q in
theorem local_ticket {p : Int} {i k : Nat} (e : ↑k-p=↑w.length+↑i) :
    Ticket w p (period*k+67) ↔ w[i]?=some true := by
  constructor
  · rintro ⟨l,r,j,z,h⟩
    unfold period at r
    rwa [show j=i by omega] at h
  exact fun h => ⟨k,rfl,i,e,h⟩

theorem local_active {p : Int} {i k : Nat} (e : ↑k-p=↑w.length+↑i) :
    Active (run (board w) (period*k+67)) p ↔ w[i]?=some true :=
  (ready q _ _).trans (local_ticket e)

end Rule30.ForwardLoom.Forge.Drive
