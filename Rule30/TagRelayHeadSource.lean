import Rule30.TagRelayHeadRead

/-! Three independent decisions issue words of lengths two, two and
three. Any number of old de0000 blocks precede the generated suffix.
Both old digits d and e are free on each traversal. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Ivy.Fifo (Word line takeOne)

def program : CTS.Program := ⟨6,by decide,fun i =>
  [[true,true],[false,true],[false,false,true],[],[],[false,false,true]][i.val]!⟩
def older (ds : Word) := ds.length%6=0 ∧ ∀j, j<ds.length → 2≤j%6 → ds[j]?.getD false=false
def seed (a b c : Bool) (ds : Word) := a::b::c::ds
def issued (a b c : Bool) := (if a then [true,true] else []) ++
  (if b then [false,true] else []) ++ (if c then [false,false,true] else [])
def startOf (ds : Word) := 3+ds.length
def source (a b c : Bool) (ds : Word) := line program (seed a b c ds)
def app (k : Nat) := Ivy.Fifo.table program (3+k)
def triple (a b c : Bool) := Queue.input [a,b,c]
def showHead (w : Word) := w.head?.getD false

variable {a b c : Bool} {ds : Word} {k j : Nat}

theorem digits (a b c : Bool) :
    Hub.first (triple a b c)=a ∧ Hub.second (triple a b c)=b ∧
      Hub.third (triple a b c)=c := by decide +revert +kernel

theorem pack (i : Value) : triple (Hub.first i) (Hub.second i) (Hub.third i)=i :=
  by decide +revert +kernel

theorem distinct (i q : Value)
    (h : issued (Hub.first i) (Hub.second i) (Hub.third i)=
      issued (Hub.first q) (Hub.second q) (Hub.third q)) : i=q := by
  decide +revert +kernel

theorem source.step (a b c : Bool) (ds : Word) (k : Nat) :
    source a b c ds (k+1)=takeOne (Ivy.Fifo.table program k) (source a b c ds k) :=
  Ivy.Fifo.tick _ _ _

theorem source.initial (a b c : Bool) (ds : Word) :
    source a b c ds 3=ds++issued a b c := by
  rw [source.step,source.step,source.step]
  change takeOne [false,false,true] (takeOne [false,true] (takeOne [true,true] (seed a b c ds)))=_
  cases a <;> cases b <;> cases c <;> simp [takeOne,seed,issued]

theorem source.early (a b c : Bool) (ds : Word) :
    showHead (source a b c ds 0)=a ∧ showHead (source a b c ds 1)=b ∧
      showHead (source a b c ds 2)=c := by
  rw [source.step,source.step,source.step]
  change showHead (seed a b c ds)=a ∧ showHead (takeOne [true,true] (seed a b c ds))=b ∧
    showHead (takeOne [false,true] (takeOne [true,true] (seed a b c ds)))=c
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem source.walk (a b c : Bool) (h : older ds) (j : Nat) (l : j≤ds.length) :
    source a b c ds (3+j)=ds.drop j++issued a b c := by
  induction j with
  | zero => exact source.initial _ _ _ _
  | succ j ih =>
    have w : j<ds.length := by omega
    have q := ih (by omega)
    rw [List.drop_eq_getElem_cons w] at q
    rw [←Nat.add_assoc,source.step,q,List.cons_append]
    by_cases d : 2≤j%6
    · have z := h.2 j w d
      rw [List.getElem?_eq_getElem w,Option.getD_some] at z
      rw [z,takeOne]
      rfl
    have e : Ivy.Fifo.table program (3+j)=[] := by
      have u : Ivy.Fifo.cursor program (3+j)=⟨3,by decide⟩ ∨ Ivy.Fifo.cursor program (3+j)=⟨4,by decide⟩ := by
        have y : (3+j)%6=3 ∨ (3+j)%6=4 := by omega
        rcases y with t|t
        · exact Or.inl (Fin.ext t)
        exact Or.inr (Fin.ext t)
      unfold Ivy.Fifo.table
      rcases u with t|t <;> rw [t] <;> rfl
    rw [e,takeOne]
    simp

theorem source.read (a b c : Bool) (h : older ds) (l : j<ds.length) :
    showHead (source a b c ds (3+j))=ds[j]?.getD false := by
  rw [source.walk _ _ _ h _ (Nat.le_of_lt l),List.drop_eq_getElem_cons l,
    List.getElem?_eq_getElem l]
  rfl

theorem released (a b c : Bool) (h : older ds) :
    source a b c ds (startOf ds)=issued a b c := by
  rw [startOf,source.walk _ _ _ h _ (Nat.le_refl _),List.drop_length,List.nil_append]

theorem issuedRule (h : older ds) (k : Nat) : Ivy.Fifo.table program (startOf ds+k)=app k := by
  apply congrArg program.rules
  apply Fin.ext
  change (3+ds.length+k)%6=(3+k)%6
  have u := h.1
  omega

theorem older.blocks (ds : List (Bool × Bool)) :
    older (ds.flatMap (fun u => [u.1,u.2,false,false,false,false])) := by
  induction ds with
  | nil => exact ⟨rfl,by simp⟩
  | cons u ds ih =>
    let r := ds.flatMap (fun v => [v.1,v.2,false,false,false,false])
    have q : older r := ih
    change older (u.1::u.2::false::false::false::false::r)
    have w := q.1
    refine ⟨by simp only [List.length_cons];omega,?_⟩
    intro j l d
    simp only [List.length_cons] at l
    by_cases b : j<6
    · have v : j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
      rcases v with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤j by omega)
    rw [Nat.add_comm 6]
    exact q.2 v (by omega) (by omega)

end Rule30.TagRelay.Head
