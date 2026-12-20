import Rule30.BobbinLogicReturnProcessorRead

/-! Addressed reads on the history of all previously computed bits.
Gate indices are zero based. Repeated operands and either order are
supported. Out-of-range reads return false. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open Frame
set_option Elab.async false

def atBit (xs : List Bool) (i : Nat) := xs[i]?.getD false

def pick (n i : Nat) (f : Bool → Tape) :=
  if i<n then delay i (readout f) else delay n (f false)

def observe (n i : Nat) (f : Bool → Tape) :=
  pick n i fun b => delay (n-(i+1)) (f b)

def ordered (n i j : Nat) (f : Bool → Tape) :=
  pick n i fun b => observe (n-(i+1)) (j-(i+1)) fun c => f (!(b && c))

inductive Inst where
  | const : Bool → Inst
  | nand : Nat → Nat → Inst
deriving DecidableEq, Repr

def Inst.eval (xs : List Bool) : Inst → Bool
  | .const b => b
  | .nand i j => !(atBit xs i && atBit xs j)

def Inst.page (n : Nat) (f : Bool → Tape) : Inst → Tape
  | .const b => delay n (f b)
  | .nand i j =>
    if i=j then observe n i (fun b => f (!b))
    else if i<j then ordered n i j f else ordered n j i f

variable {xs : List Bool} {n i j : Nat}

theorem pick_ok (f g : Bool → Tape) (l : xs.length=n)
    (h : ∀ b, Emits (request (xs.drop (i+1))) (f b) (request (xs.drop (i+1))) (g b)) :
    Emits (request xs) (pick n i f) (request xs) (g (atBit xs i)) := by
  subst n
  rw [pick,atBit]
  split
  · rename_i r
    have e := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons r] at e
    have m := delayed i (readout f) (xs.take i) (by rw [List.length_take];omega)
    have a := m.serial ((choose xs[i] f).serial (h xs[i]))
    change Emits (request (xs.take i) ++ request (xs[i] :: xs.drop (i+1))) _
      (request (xs.take i) ++ request (xs[i] :: xs.drop (i+1))) _ at a
    rw [←request_add,e] at a
    rw [List.getElem?_eq_getElem r]
    exact a
  rename_i r
  have f0 := h false
  rw [List.drop_eq_nil_of_le (by omega : xs.length≤i+1)] at f0
  rw [List.getElem?_eq_none (by omega : xs.length≤i)]
  simpa [request] using (delayed xs.length (f false) xs rfl).serial f0

theorem observe_ok (f : Bool → Tape) (l : xs.length=n) (i : Nat) :
    Emits (request xs) (observe n i f) (request xs) (f (atBit xs i)) := by
  apply pick_ok _ _ l
  exact fun b => delayed _ _ _ (by rw [List.length_drop,l])

theorem ordered_ok (f : Bool → Tape) (l : xs.length=n) (g : i<j) :
    Emits (request xs) (ordered n i j f) (request xs) (f (!(atBit xs i && atBit xs j))) := by
  apply pick_ok _ (fun b => f (!(b && atBit xs j))) l
  intro b
  have c : atBit (xs.drop (i+1)) (j-(i+1))=atBit xs j := by
    rw [atBit,atBit,List.getElem?_drop,show i+1+(j-(i+1))=j by omega]
  have z := observe_ok (xs:=xs.drop (i+1)) (fun d => f (!(b && d)))
      (n:=n-(i+1)) (by rw [List.length_drop,l]) (j-(i+1))
  rw [c] at z
  exact z

theorem Inst.read (a : Inst) (f : Bool → Tape) (l : xs.length=n) :
    Emits (request xs) (a.page n f) (request xs) (f (a.eval xs)) := by
  cases a with
  | const b => exact delayed n _ xs l
  | nand i j =>
    rw [page,eval]
    split
    · rename_i e
      subst j
      rw [Bool.and_self]
      exact observe_ok _ l i
    split
    · rename_i e
      exact ordered_ok f l e
    rw [Bool.and_comm]
    exact ordered_ok f l (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
