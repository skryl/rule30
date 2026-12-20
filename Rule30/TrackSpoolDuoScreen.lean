import Rule30.TrackSpoolDuoPanel

/-! A fixed list of banks indexed by symbol number and entering
state. Every occupied bank is read bit for bit. No symbol order
or carry is supplied by the observer. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q Live)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {α : Type}

abbrev Table (α : Type) := Q → Sym α → Word
def Fits (f : Table α) (r : Nat) := ∀q s,(f q s).length<r
def symbol (a : Alphabet α) (i : Nat) :=
  (a.symbols.find? fun s => a.place s==i).getD .junk
def group (a : Alphabet α) (r : Nat) (y : Row) (s : Nat) (z : Int) (f : Table α) (j : Nat) :=
  let h := fun q => packet y s z r j q (f q (symbol a j))
  h ⟨false,false⟩ ++ h ⟨true,false⟩ ++ h ⟨false,true⟩ ++ h ⟨true,true⟩
def read (a : Alphabet α) (r : Nat) (y : Row) (s : Nat) (z : Int) (f : Table α) :=
  (List.range (a.B/2)).flatMap (group a r y s z f)
def display (a : Alphabet α) (r : Nat) (y : Row) (s : Nat) (z : Int) (f : Table α) :
    Nat → Word
  | 0 => []
  | n+1 => read a r y s z f ++ display a r y s (next a r z) f n

variable {a : Alphabet α} {u : Sym α → Action} {t : Sym α}
  {x : Row} {z : Int} {s r j : Nat} {q : Q} {f : Table α}
  {v : List (Sym α)}

theorem named (a : Alphabet α) (s : Sym α) : symbol a (a.place s)=s := by
  rw [symbol]
  cases e : a.symbols.find? (fun t => a.place t==a.place s) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp e) s (a.mem_symbols s) (by simp))
  | some t =>
    have h := List.find?_some e
    exact a.injective t s (beq_iff_eq.mp h)

theorem marked (g : Live x s z q (unit a r u t)) (l : j<a.B/2) (h : Fits f r) :
    group a r (run x s) s z f j=if a.place t=j then f q t else [] := by
  have e (q : Q) := material g l (h q (symbol a j)) q
  simp only [group,e]
  by_cases p : a.place t=j
  · subst j
    rcases q with ⟨i,k⟩
    cases i <;> cases k <;> simp [named]
  simp [p]

theorem onlyOne {g : Nat → Word} {w : Word} {k j : Nat} (l : j<k)
    (h : ∀i<k,g i=if j=i then w else []) :
    (List.range k).flatMap g=w := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,h _ (by omega)]
    by_cases e : j=k
    · have d : (List.range k).flatMap g=[] := by
        rw [List.flatMap_eq_nil_iff]
        intro i v
        have := List.mem_range.mp v
        rw [h _ (by omega),if_neg (by omega)]
      rw [if_pos e,d,List.nil_append]
    rw [if_neg e,List.append_nil,ih (by omega) (fun i b => h i (by omega))]

theorem decoded (g : Live x s z q (unit a r u t)) (h : Fits f r) :
    read a r (run x s) s z f=f q t :=
  onlyOne (a.inside t) (fun _ l => marked g l h)

theorem complete (g : Live x s z q (strip a r u v)) (h : Fits f r) :
    display a r (run x s) s z f v.length=output u f q v := by
  induction v generalizing z q with
  | nil => rfl
  | cons t v ih =>
    rw [List.length_cons,display,decoded (first g) h,ih (passed g),output]

end Rule30.TrackSpool.Duo
