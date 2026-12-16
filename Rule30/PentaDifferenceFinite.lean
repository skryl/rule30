import Rule30.PentaDifferenceBurst

/-! A finite input is followed by pairs of zeroes. The infinite
stream theorem now gives the tag alarm for any finite records. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Balance (detector)
set_option Elab.async false

def padded (s : Data) : Stream := fun i => s[i]?.getD (false,false)
def board (s : Data) := row (padded s)

theorem nth (s : Data) (i : Nat) (l : i<s.length) : padded s i=s[i] := by
  rw [padded,List.getElem?_eq_getElem l]
  rfl

theorem blank (s : Data) (i : Nat) (l : s.length≤i) : padded s i=(false,false) := by
  rw [padded,List.getElem?_eq_none l];rfl

theorem atIndex (s t : Data) (p : Pair) : padded (s++p::t) s.length=p := by
  rw [padded,List.getElem?_append_right (by omega),Nat.sub_self];rfl

theorem finite (s : Data) : drains (sourceWord s) ↔ ¬Quiet (padded s) := by
  rw [correct,changes]
  constructor
  · rintro ⟨p,m,g⟩ h
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
    have a := h i
    rw [nth s i l,g] at a
    contradiction
  intro e
  obtain ⟨i,h⟩ := (either _).resolve_left e
  have g := h.1
  by_cases l : i<s.length
  · rw [nth _ _ l] at g
    exact ⟨_,List.getElem_mem l,g⟩
  rw [blank _ _ (by omega)] at g
  contradiction

theorem alarm (s : Data) : detector.eventually (board s) ↔ drains (sourceWord s) :=
  (stream _).trans (finite s).symm

theorem column (s : Data) : rings (board s) ↔ drains (sourceWord s) :=
  (vertical _).trans (finite s).symm

theorem heartbeat (s : Data) :
    (∀t,run (board s) t (-7)=beat t) ↔ ¬drains (sourceWord s) := by
  rw [board,oscillator,finite]
  simp

theorem aligned (s t : Data) (p : Pair) :
    let z := board (s++p::t)
    let w := sourceWord (s++p::t)
    let j := pin s.length
    let d := run z 1 j
    z (j-1)=p.1 ∧ z j=false ∧ z (j+1)=p.2 ∧ d=diff p ∧
    (packet p)[9]?=some d ∧
    (∃ r,tape w (w.length+18*s.length+9)=d::r) ∧
    (rings z ↔ drains w) := by
  have a := raw (padded (s++p::t)) s.length
  have b := read (padded (s++p::t)) s.length
  rw [atIndex] at a b
  dsimp only
  rw [board,b]
  exact ⟨a.1,a.2.1,a.2.2,rfl,(localWrite p).2.2,contact _ _ _,column _⟩

end Rule30.Penta.Slant.Difference
