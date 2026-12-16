import Rule30.PentaSpliceBellInstall

/-! One binary encoding for the entire family. Read a register bit
followed by mode-operand pairs. Both exteriors are fixed, and only a
linear number of cells varies with the program. -/
namespace Rule30.Penta.Splice.Bell
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def word (u : Program) (d : Bool) := d::u.flatMap (fun z => [z.1,z.2])
def parse : List Bool → Program
  | p::b::xs => (p,b)::parse xs
  | _ => []

theorem parse_flat (u : Program) :
    parse (u.flatMap (fun z => [z.1,z.2]))=u := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    obtain ⟨p,b⟩ := z
    rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append,parse,ih]

def length (n : Nat) := (base n-5).toNat

def payload (u : Program) (d : Bool) :=
  List.ofFn fun j : Fin (length u.length) => row u d (13+j.val)

def west : Period where
  bits := List.ofFn fun j : Fin 143 => bit (50-↑j.val)
  positive := by rw [List.length_ofFn];decide

def blank : Period := ⟨[false],by decide⟩

def code : Encoding where
  left := west
  right := blank
  start _ := 13
  data w := payload (parse w.tail) (w.head?.getD false)

theorem data (u : Program) (d : Bool) : code.data (word u d)=payload u d := by
  simp only [code,word,List.tail_cons,List.head?_cons,Option.getD_some,parse_flat]

theorem size (u : Program) (d : Bool) :
    (code.data (word u d)).length=length u.length := by rw [data,payload,List.length_ofFn]

theorem budget (u : Program) (d : Bool) :
    let l := (code.data (word u d)).length
    2107*u.length+300≤l ∧ l≤2107*u.length+442 := by
  rw [size]
  unfold length base port Pin.place delay;dsimp only;omega

theorem encoded (u : Program) (d : Bool) : code.row (word u d)=row u d := by
  funext i
  rw [Encoding.row,data,show code.start (word u d)=13 by rfl]
  split
  · next l =>
    have h : Ready (row u d) u d := ready _ _ _
    rw [exterior h i l]
    simp only [code,west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  dsimp only [payload]
  split
  · next l =>
    rw [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;dsimp only;omega
  next l =>
    rw [List.length_ofFn] at l
    rw [finite u d i (by unfold length at l;omega)]
    change blank.read _=false
    have q : ∀n,blank.read n=false := by intro n;simp [blank,Period.read]
    exact q _

end Rule30.Penta.Splice.Bell
