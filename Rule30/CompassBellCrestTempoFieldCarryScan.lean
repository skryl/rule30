import Rule30.CompassBellCrestTempoFieldCarryCode

/-! Arbitrarily many OR tests. An edited raw tap at a card
changes what the remaining jobs will parse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Pulse (Word)
open CTS (next initial)

def card (b : Bool) : Card := ⟨14,b⟩
def list (w : Word) := w.map card
def compile : Compiler := fun w => (list w,false)
def any (w : Word) := w.any id

theorem output (a b : Bool) : (card b).output a=(a||b) := by
  cases a <;> cases b <;> decide

theorem changed (a b e f : Bool) : (card b).changed a e f=((a ^^ e)||(b ^^ f)) := by
  cases a <;> cases b <;> cases e <;> cases f <;> decide

theorem scan (w : Word) (a : Bool) : eval (list w) a=(a||any w) := by
  induction w generalizing a with
  | nil => cases a <;> rfl
  | cons b w ih =>
    rw [list,List.map_cons,eval,output,←list,ih,any,any,List.any_cons]
    exact Bool.or_assoc ..

theorem positive (w : Word) :
    Halts CTS.next (Duo.target false).marked (initial (Duo.program false) w) ↔ any w=true := by
  induction w with
  | nil =>
    exact iff_of_false (fun g => Duo.zeros false 0 g.choose g.choose_spec) (by decide)
  | cons b w ih =>
    cases b
    · change _ ↔ any w=true
      rw [←ih]
      have r : CTS.next (initial (Duo.program false) (false::w))=
          initial (Duo.program false) w := by simp [CTS.next,initial,Duo.program]
      constructor
      · rintro ⟨i,h⟩
        cases i
        · cases h.2
        rw [iterateSource,r] at h
        exact ⟨_,h⟩
      rintro ⟨i,h⟩
      exact ⟨i+1,by rw [iterateSource,r];exact h⟩
    exact iff_of_true ⟨0,rfl,rfl⟩ rfl

theorem all (w : Word) (i : Nat) :
    Column.Heartbeat.breaks ((code compile).row w) i ↔
      Halts CTS.next (Duo.target false).marked (initial (Duo.program false) w) ∧
      i=314+30580*w.length := by
  rw [watches,positive]
  simp only [compile,scan,Bool.false_or,dateAt]
  simp only [list,List.length_map]

theorem trialAt (u v : Word) (b : Bool) :
    let x := (code compile).row (u++b::v)
    let z := run x (1668*u.length)
    let j := slot (u++b::v).length (card b::list v)
    z j=any u ∧ Contacts (run z 1100) (j-1100) (any u) b ∧
      run z 1668 (j-1181)=(any u||b) := by
  have h := runs compile (u++b::v)
  simp only [compile,list,List.length_map,List.map_append,List.map_cons] at h
  have r := h.reached
  rw [←show list u=u.map card from rfl,←show list v=v.map card from rfl] at r
  simp only [scan,Bool.false_or,output] at r
  simp only [time,list,List.length_append,List.length_cons,List.length_map] at r ⊢
  exact ⟨r.1,r.2.1,r.2.2.2.2⟩

theorem editAt (u v : Word) (b e f : Bool) (i : Nat) :
    let x := (code compile).row (u++b::v)
    FieldBeat.breaks (history x (list u) (card b) (list v) false e f) i ↔
      (((any u ^^ e)||(b ^^ f))||any v)=true ∧ i=314+30580*(u++b::v).length := by
  have h := runs compile (u++b::v)
  simp only [compile,list,List.map_append,List.map_cons] at h
  have r := h.breaks e f i
  rw [←show list u=u.map card from rfl,←show list v=v.map card from rfl] at r
  simp only [scan,Bool.false_or,changed] at r
  simp only [dateAt,list,List.length_append,List.length_cons,List.length_map] at r ⊢
  exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
