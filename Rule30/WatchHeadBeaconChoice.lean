import Rule30.WatchHeadBeaconCopy

/-!
One fixed upper bank and an input also acting as its own active
word. A final one guarantees a productive symbol. Every other
bit can decide whether this observer ever sees an empty queue.
The decisive bank choice is a single physical write at a fixed
delay. It is independent of the temporal classifier in this example.
-/
namespace Rule30.HeadBeacon.Choice
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadEmitter (Book catalog)
open CTS (Config halted)

def book : Book where
  code := fun u _ => if u then [true,true] else []
  mark := 0
  mask := 0

def entry (x : Word) := (encoding book id).row x
def Stops (x : Word) := ∃ t,trial (fun y => y 12) (entry x) (bound x x) t=true

theorem table (z : Word) (i : Fin (machine book z).size) :
    (machine book z).rules i=if key z false then [true,true] else [] := by
  simp [machine,book]

theorem drain {z : Word} (d : key z false=false) (v : Config (machine book z)) :
    halted (iterateSource CTS.next v v.tape.length) := by
  cases v with
  | mk i w =>
    dsimp only
    induction w generalizing i with
    | nil => rfl
    | cons b w ih =>
      let j : Fin (machine book z).size := ⟨(i.val+1)%4,by change _<4;omega⟩
      have h : CTS.next (p:=machine book z) ⟨i,b::w⟩=⟨j,w⟩ := by
        cases b
        · rfl
        change (⟨j,w++(machine book z).rules i⟩ : Config (machine book z))=⟨j,w⟩
        rw [table,d,if_neg (by decide),List.append_nil]
      rw [List.length_cons,iterateSource,h]
      exact ih j

theorem persists {z : Word} (d : key z false=true) (v : Config (machine book z))
    (h : true∈v.tape) (k : Nat) : true∈(iterateSource CTS.next v k).tape := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rw [iterateSource]
    apply ih
    cases v with
    | mk i w =>
      cases w with
      | nil => simp at h
      | cons b w =>
        cases b
        · simpa [CTS.next] using h
        simp [CTS.next,table,d]

theorem criterion (x : Word) (l : true∈x) : Stops x ↔ key x false=false := by
  have a : 0<(id x).length := List.length_pos_of_mem l
  unfold Stops entry
  have g := emptyTape book id x a
  simp only [id_eq] at g
  rw [←g]
  constructor
  · rintro ⟨k,h⟩
    cases e : key x false
    · rfl
    have p := persists e (CTS.initial (machine book x) x) l k
    rw [show (iterateSource CTS.next (CTS.initial (machine book x) x) k).tape=[] from h] at p
    contradiction
  intro e
  exact ⟨_,drain e _⟩

theorem stopping (w : Word) : Stops (w++[true]) ↔ carry w=true := by
  rw [criterion _ (by simp),lastBit]
  cases carry w <;> decide

/-- The words on each side of the equivalence have the same
length and differ at exactly position k. -/
theorem every (n k : Nat) (a : k<n) :
    ∃ u v : Word,u.length=k ∧ u.length+v.length+1=n ∧
      (Stops ((u++false::v)++[true]) ↔ ¬Stops ((u++true::v)++[true])) := by
  obtain ⟨u,v,l,r,h⟩ := essential n carry (odd n) k a
  refine ⟨u,v,l,r,?_⟩
  rw [stopping,stopping]
  exact (show ∀ a b : Bool,a≠b → (a=true ↔ ¬b=true) by decide) _ _ h

end Rule30.HeadBeacon.Choice
