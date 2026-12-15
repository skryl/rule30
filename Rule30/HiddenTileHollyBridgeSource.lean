import Rule30.HiddenTileHollySerialMachine

/-! One fixed cyclic tag program. The initial tape contains a pair
of independently chosen bits followed by any number of blocks d00.
The first two appends wait behind every original block. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (line takeOne Word)
open Queue (input tape)

def program : CTS.Program := ⟨3,by decide,fun i => [[false,true],[true],[]][i.val]!⟩
def older : Word → Word
  | [] => []
  | d::ds => d::false::false::older ds
def seed (a b : Bool) (ds : Word) := a::b::older ds
def issued (a b : Bool) := (if a then [false,true] else []) ++ (if b then [true] else [])
def date (j : Nat) := 2+3*j
def drain (ds : Word) := date ds.length
def source (a b : Bool) (ds : Word) := line program (seed a b ds)
def stops (a b : Bool) (k : Nat) := if a then !b && decide (4≤k) else !b || decide (1≤k)

variable {a b d : Bool} {ds tail : Word} {j k : Nat}

theorem older.length (ds : Word) : (older ds).length=3*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [older,List.length_cons,ih];omega

theorem seed.length (a b : Bool) (ds : Word) : (seed a b ds).length=drain ds := by
  simp only [seed,drain,date,List.length_cons,older.length];omega

theorem rule (j k : Nat) :
    Ivy.Fifo.table program (date j+k)=Ivy.Fifo.table program (2+k) := by
  apply congrArg program.rules
  apply Fin.ext
  change (date j+k)%3=(2+k)%3
  unfold date
  omega

theorem first (a b : Bool) (ds : Word) :
    source a b ds 1=b::(older ds++if a then [false,true] else []) := by
  rw [source,Ivy.Fifo.tick]
  change takeOne [false,true] (seed a b ds) = _
  cases a <;> simp [takeOne,seed]

theorem launched (a b : Bool) (ds : Word) :
    source a b ds 2=older ds++issued a b := by
  rw [source,Ivy.Fifo.tick]
  change takeOne [true] (source a b ds 1)=_
  rw [first]
  cases b <;> simp [issued,takeOne]

theorem waiting (h : ds.drop j=d::tail)
    (e : source a b ds (date j)=older (ds.drop j)++issued a b) :
    source a b ds (date j)=d::false::false::(older tail++issued a b) ∧
    source a b ds (date j+1)=false::false::(older tail++issued a b) ∧
    source a b ds (date j+2)=false::(older tail++issued a b) ∧
    source a b ds (date (j+1))=older tail++issued a b := by
  rw [h,older,List.cons_append,List.cons_append,List.cons_append] at e
  have u : source a b ds (date j+1)=false::false::(older tail++issued a b) := by
    rw [source,Ivy.Fifo.tick,←source,e,←Nat.add_zero (date j),rule]
    change takeOne [] (d::false::false::(older tail++issued a b))=_
    cases d <;> simp [takeOne]
  have v : source a b ds (date j+2)=false::(older tail++issued a b) := by
    rw [source,Ivy.Fifo.tick,←source,u]
    rfl
  refine ⟨e,u,v,?_⟩
  rw [show date (j+1)=date j+2+1 by unfold date;omega,source,Ivy.Fifo.tick,←source,v]
  rfl

theorem phase (a b : Bool) (l : j≤ds.length) :
    source a b ds (date j)=older (ds.drop j)++issued a b := by
  induction j with
  | zero => exact launched a b ds
  | succ j ih =>
    have h := List.drop_eq_getElem_cons (show j<ds.length by omega)
    exact (waiting h (ih (by omega))).2.2.2

theorem release (a b : Bool) (ds : Word) :
    source a b ds (drain ds)=issued a b := by
  rw [drain,phase a b (Nat.le_refl _),List.drop_length]
  rfl

theorem unspent (a b : Bool) (l : k<drain ds) : source a b ds k≠[] := by
  by_cases z : k=0
  · subst k
    exact List.cons_ne_nil _ _
  by_cases o : k=1
  · rw [o,first]
    simp
  let j := (k-2)/3
  have q : j<ds.length := by unfold j;unfold drain date at l;omega
  have h := waiting (List.drop_eq_getElem_cons q) (phase a b (Nat.le_of_lt q))
  rcases (show k=date j ∨ k=date j+1 ∨ k=date j+2 by unfold date j;omega) with r|r|r
  · rw [r,h.1];simp
  · rw [r,h.2.1];simp
  rw [r,h.2.2.1];simp

abbrev Slot := Fin 7
def slot (k : Nat) : Slot := ⟨if k<4 then k else 4+(k-4)%3,by split <;> omega⟩
def next (j : Slot) : Slot := ⟨if j.val=6 then 4 else j.val+1,by split <;> omega⟩
def entry (a b : Bool) (m : Slot) : Value :=
  [[4,4,4,4,4,4,4],[0,4,4,4,4,4,4],[6,0,6,0,4,4,4],[7,2,1,7,2,1,7]][2*a.toNat+b.toNat]![m.val]!
def output (a b : Bool) (k : Nat) := entry a b (slot k)

theorem advance (a b : Bool) (k : Nat) :
    takeOne (Ivy.Fifo.table program (2+k)) (tape (output a b k))=tape (output a b (k+1)) := by
  have h : slot (k+1)=next (slot k) := by
    apply Fin.ext
    simp only [slot,next]
    split <;> split <;> split <;> omega
  have q : Ivy.Fifo.table program (2+k)=Ivy.Fifo.table program (2+(slot k).val) := by
    apply congrArg program.rules
    apply Fin.ext
    change (2+k)%3=(2+(slot k).val)%3
    simp only [slot]
    split <;> omega
  rw [q,output,output,h]
  exact (by decide +kernel : ∀a b : Bool,∀i : Slot,
    takeOne (Ivy.Fifo.table program (2+i.val)) (tape (entry a b i))=tape (entry a b (next i))) _ _ _

theorem after (a b : Bool) (ds : Word) (k : Nat) :
    source a b ds (drain ds+k)=tape (output a b k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,release]
    decide +revert
  | succ k ih =>
    rw [←Nat.add_assoc,source,Ivy.Fifo.tick,←source,ih,drain,rule,advance]

theorem stop (a b : Bool) (k : Nat) : output a b k=4 ↔ stops a b k=true := by
  have h : entry a b (slot k)=4 ↔ stops a b (slot k).val=true :=
    (by decide +kernel : ∀a b : Bool,∀i : Slot,entry a b i=4 ↔ stops a b i.val=true) _ _ _
  rw [output,h]
  cases a <;> cases b <;> simp [stops,slot] <;> split <;> omega

theorem empty (a b : Bool) (ds : Word) (k : Nat) :
    source a b ds (drain ds+k)=[] ↔ stops a b k=true := by
  rw [after,←stop]
  exact (by decide : ∀i : Value,tape i=[] ↔ i=4) _

end Rule30.HiddenTile.Holly.Home.Bridge
