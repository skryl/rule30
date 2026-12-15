import Rule30.CompassBellCrestPadded

/-!
A reusable installation interface. At each depth the encoder
supplies a list of independent requests, padded to the number
of frame slots. It must justify the interpretation of each list
on silent prefixes and a finite depth bound for the table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Aligned (Before First frame)
open Padded (offset span)

structure Deck (p : Target) where
  height : Nat
  data : Word → Nat → Word
  fits : ∀ w d, (data w d).length≤span p w d
  current : ∀ w d, Before p (p.start w) d →
    (true∈data w d ↔ p.reports (frame p (p.start w) d))
  early : ∀ w d, First p (p.start w) d → d<height

namespace Deck
variable {p : Target} (a : Deck p)

def line (w : Word) (d : Nat) :=
  a.data w d ++ List.replicate (span p w d-(a.data w d).length) false

def lines (w : Word) : Nat → Word
  | 0 => []
  | d+1 => lines w d++a.line w d

def requests (w : Word) := a.lines w a.height
def address (w : Word) := Aligned.image (a.requests w) w
def code := Growth.recode Scope.code a.address

theorem counted (w : Word) (d : Nat) : (a.lines w d).length=offset p w d := by
  induction d with
  | zero => rw [lines,Padded.origin];rfl
  | succ d ih =>
    have := a.fits w d
    rw [lines,List.length_append,line,List.length_append,List.length_replicate,
      ih,Padded.more]
    omega

theorem assigned (w : Word) :
    (a.address w).length=3*(offset p w a.height+w.length) := by
  rw [address,Aligned.size,requests,counted]

theorem encoded (w : Word) : a.code.row w=Scope.board (a.address w) := rfl

theorem budget (w : Word) :
    a.code.left.bits.length=143 ∧ a.code.right.bits.length=2 ∧
    a.code.start w=9 ∧ (a.code.data w).length=694+861*(offset p w a.height+w.length) := by
  have e := Scope.budget (a.address w)
  rw [assigned] at e
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.trans (by omega)⟩

theorem before (w : Word) (d : Nat) :
    true∉a.lines w d ↔ Before p (p.start w) d := by
  induction d with
  | zero => exact iff_of_true (by simp [lines]) (fun _ l => by omega)
  | succ d ih =>
    have z : true∈a.line w d ↔ true∈a.data w d := by simp [line,List.mem_replicate]
    rw [lines,List.mem_append,z,not_or,ih]
    constructor
    · rintro ⟨h,g⟩
      exact h.next (mt (a.current w d h).mpr g)
    intro h
    have e : Before p (p.start w) d := fun i l => h i (by omega)
    exact ⟨e,mt (a.current w d e).mp (h d (by omega))⟩

theorem lead (w : Word) {d k : Nat} (l : d≤k) :
    ∃ v, a.lines w k=a.lines w d++v := by
  induction k with
  | zero => rw [show d=0 by omega];exact ⟨[],by simp⟩
  | succ k ih =>
    by_cases h : d=k+1
    · rw [h];exact ⟨[],by simp⟩
    obtain ⟨u,e⟩ := ih (by omega)
    exact ⟨u++a.line w k,by rw [lines,e,List.append_assoc]⟩

end Deck
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
