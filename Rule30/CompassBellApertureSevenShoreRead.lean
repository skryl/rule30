import Rule30.CompassBellApertureSevenShorePair

/-!
Parse raw binary tapes by the positions of their ones modulo
the program size. No cyclic-tag step is needed for this decoder.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore

open Tag (Table Bits Phase)
open Well (scanner Token Tape cells)

section
variable {α : Type} [DecidableEq α]

def parse (t : Table α) : Nat → Bits → List α
  | _,[] => []
  | i,b::w =>
    let u := parse t (i+1) w
    if b then t.read (t.slot i)::u else u

variable (t : Table α)

theorem zeros (i n : Nat) (w : Bits) :
    parse t i (List.replicate n false++w)=parse t (i+n) w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,parse,if_neg (by decide),ih,
      show i+1+n=i+(n+1) by omega]

theorem before (i : Nat) (a : α) (w : Bits) :
    parse t i (t.token a++w)=t.read (t.slot (i+t.addr a))::parse t (i+t.width a) w := by
  rw [Tag.Table.token,List.append_assoc,List.cons_append,zeros,parse,if_pos rfl,zeros,
    show i+t.addr a+1+(t.width a-t.addr a-1)=i+t.width a by have := t.spacing a;omega]

theorem parsed (w : List α) (i : Nat) (p : Phase) (h : t.slot i=t.slot (t.boundary p)) :
    parse t i (t.encode w)=w := by
  have later {i : Nat} {p : Phase} (j : Nat) (e : t.slot i=t.slot (t.boundary p)) :
      t.slot (i+j)=t.slot (t.boundary p+j) := by
    apply Fin.ext
    change (i+j)%t.size=(t.boundary p+j)%t.size
    rw [←Nat.mod_add_mod i,show i%t.size=t.boundary p%t.size from congrArg Fin.val e,
      Nat.mod_add_mod]
  induction w generalizing i p with
  | nil => rfl
  | cons a w ih =>
    change parse t i (t.token a++t.encode w)=_
    rw [before,later _ h,←Tag.Table.position,(t.decode p a).2]
    rw [ih _ (p+t.delta a) ((later _ h).trans (t.fresh p a))]

theorem recover (w : List α) : parse t 0 (t.encode w)=w :=
  parsed t _ _ 0 (by rw [Tag.Table.boundary,show (0:Phase).val=0 by rfl,Nat.mul_zero])

end

def unpack : Token → Option Scan.Digit
  | .dc _ d _ => some d
  | _ => none

def read (w : Bits) := (parse (scanner machine) 0 w).filterMap unpack

def tape (s : Row) (d m k : Nat) : Bits :=
  (scanner machine).encode (Well.board k m 28 (line s d))

theorem initial (s : Row) (d m k : Nat) :
    CTS.initial (scanner machine).program (tape s d m k)=Stable machine s d m k :=
  ((scanner machine).initial _).symm

private theorem lift (n : Nat) (f : Nat → Token) :
    cells n f=(List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Well.longer,ih,List.range_succ,List.map_append];rfl

theorem contents (s : Row) (d m k : Nat) :
    read (tape s d m k)=(List.range m).map (line s d) := by
  rw [read,tape,recover,Well.board,Well.first,lift,lift]
  simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
    List.filterMap_map,Function.comp_def,unpack,List.nil_append,List.append_nil]
  simp

end Rule30.Watched.Control.Seven.Edge.Shore
