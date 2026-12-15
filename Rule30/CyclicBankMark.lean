import Rule30.CyclicBankHalts

/-! One high record follows an arbitrary finite list of low records.
The fixed station sees a word exactly on the emptying branch. Every
other time is excluded. The temporal test inspects only site 292. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def low (b : Bool) : Record := ⟨b,false⟩
def marked (u : List Bool) (x : Bool) : List Record := u.map low ++ [⟨x,true⟩]
def ordinal (u : List Bool) := u.length+1
def trial (u : List Bool) (x : Bool) := seed (marked u x)

theorem marked.last (u : List Bool) (x : Bool) :
    tape (marked u x) ↑(ordinal u)=⟨x,true⟩ := by
  rw [ordinal,tape.record,marked,List.getElem?_append_right (by simp)]
  simp

theorem marked.other (u : List Bool) (x : Bool) (i : Int) (h : i≠↑(ordinal u)) :
    tape (marked u x) i=tape (u.map low) i := by
  by_cases a : i≤0
  · rw [tape.first _ _ a,tape.first _ _ a]
  have o : ordinal u = u.length+1 := rfl
  by_cases b : i<↑(ordinal u)
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, i=↑(k+1) := ⟨i.toNat-1,by omega⟩
    rw [tape.record,tape.record,marked,List.getElem?_append_left (by rw [List.length_map];omega)]
  have l : (marked u x).length=u.length+1 := by simp [marked]
  rw [tape.last _ _ (by omega),tape.last _ _ (by rw [List.length_map];omega)]

theorem marked.trigger (u : List Bool) (x : Bool) (i : Int) :
    active (tape (marked u x) i)=true ↔ i=↑(ordinal u) ∧ x=false := by
  by_cases b : i=↑(ordinal u)
  · subst i;rw [marked.last];simp [active]
  rw [marked.other u x i b]
  have a : active (tape (u.map low) i)=false := by
    by_cases l : i≤0
    · rw [tape.first _ _ l];rfl
    obtain ⟨n,rfl⟩ : ∃ n : Nat, i=↑(n+1) := ⟨i.toNat-1,by omega⟩
    rw [tape.record,List.getElem?_map]
    cases u[n]? <;> simp [active,blank,low]
  simp [a,b]

theorem marked.stops (u : List Bool) (x : Bool) :
    Stops (beginTape (source (marked u x))) ↔ x=false := by
  have zero : (u.map low).flatMap again=[] := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.map_cons,List.flatMap_cons,ih]
      cases b <;> rfl
  rw [Rule30.CyclicBank.stops,marked,List.flatMap_append,zero,List.nil_append]
  cases x <;> decide

theorem marked.flip (u : List Bool) (x : Bool) :
    flip (tape (marked u x)) ↑(ordinal u)=tape (marked u (!x)) := by
  funext i
  rw [Rule30.CyclicBank.flip]
  split
  next h => subst i;rw [marked.last,marked.last]
  next h => rw [marked.other _ _ _ h,marked.other _ _ _ h]

theorem marked.alarm (u : List Bool) (x : Bool) (t : Nat) :
    (late.fires (run (trial u x) t) ↔ t=272*ordinal u+55 ∧ x=false) ∧
    (notice (later (seen (trial u x) t))=true ↔ t=272*ordinal u+53 ∧ x=false) := by
  have a := late.timing (tape (marked u x)) t
  rw [marked.trigger] at a
  rw [trial,seed,a.1,a.2]
  constructor <;> constructor <;> rintro ⟨p,q⟩
  · exact ⟨by omega,q.2⟩
  · exact ⟨by omega,by omega,q⟩
  · exact ⟨by omega,q.2⟩
  exact ⟨by omega,by omega,q⟩

theorem marked.correct (u : List Bool) (x : Bool) :
    Stops (beginTape (source (marked u x))) ↔ late.eventually (trial u x) := by
  rw [marked.stops]
  exact ⟨fun e => ⟨_,(marked.alarm u x _).1.mpr ⟨rfl,e⟩⟩,
    fun ⟨t,h⟩ => ((marked.alarm u x t).1.mp h).2⟩

theorem marked.temporal (u : List Bool) (x : Bool) :
    Stops (beginTape (source (marked u x))) ↔
      ∃ t, notice (later (seen (trial u x) t))=true := by
  rw [marked.stops]
  exact ⟨fun e => ⟨_,(marked.alarm u x _).2.mpr ⟨rfl,e⟩⟩,
    fun ⟨t,h⟩ => ((marked.alarm u x t).2.mp h).2⟩

end Rule30.CyclicBank
