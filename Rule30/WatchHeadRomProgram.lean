import Rule30.WatchHeadRomSignals

/-!
Every row of the program holds a whole appendant, its length
in unary, and two binary return counts. The first tile
is reserved for the marked instruction. A zero continuation bit
terminates the selected program row. Its position and even the
width of the whole program are absent from the reader.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan.Packed (pack pack_lt pack_bit)

structure Source where
  rules : Nat → Word
  input : Word

instance : CoeFun Source (fun _ => Nat → Word) := ⟨Source.rules⟩

def archive : Option Bool → Fin 16
  | none => 0
  | some false => 1
  | some true => 15

def span (w : Word) : Nat := if w=[] then 0 else 5*(w.length+2)
def limit (r : Source) :=
  max (max (span (r 0)) (span (r 1))) (max (span (r 2)) (span (r 3)))

def number (w : Word) : Nat → Nat
  | 1 => body w-14
  | 2 => body (false::w)-474
  | _ => 0

def coil (w : Word) (i : Nat) : Bool :=
  let k := i/5
  match i%5 with
  | 0 => decide (k<span w)
  | 3 => decide (k<w.length)
  | 4 => w[k]?.getD false
  | c => (number w c).testBit k

def boundary (r : Source) := 2+5*limit r

def program (r : Source) (m : Nat) : Deck where
  length := boundary r + r.input.length + 1
  get := fun i => if i<boundary r then
      ⟨pack (fun j => if i=0 then decide (j=m) else coil (r j) (i-1)) 4,pack_lt _ _⟩
    else archive r.input[i-boundary r]?

def emit (r : Source) (j : Nat) (w : Word) := if w.head?=some true then r (j%4) else []
def state (r : Source) (m j : Nat) (w : Word) := row (program r m) j w

theorem fits (r : Source) (j : Nat) (w : Word) :
    span (emit r j w)≤limit r := by
  unfold emit limit
  split
  · have : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> omega
  exact Nat.zero_le _

theorem inactiveProgram (i : Nat) : coil [] i=false := by
  have z (k : Nat) : number [] k=0 := by
    match k with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  unfold coil
  split <;> simp [span,z]

theorem alarm (r : Source) (m j : Nat) (w : Word) :
    read (state r m j w) 0=decide (w.head?=some true ∧ j%4=m) := by
  rw [state,parallel _ _ _ _ (by unfold program;dsimp;omega),answer]
  simp only [program,if_pos (show 0<boundary r by unfold boundary;omega),pack_bit,decide_eq_true (show j%4<4 by omega),Bool.true_and,if_pos rfl]
  split <;> simp_all

theorem line (r : Source) (m j : Nat) (w : Word) (i : Nat) (a : i≤5*limit r) :
    read (state r m j w) (1+i)=coil (emit r j w) i := by
  have v : 1+i<boundary r := by unfold boundary;omega
  have g : 1+i<(program r m).length := by unfold program;dsimp;omega
  rw [state,parallel _ _ _ _ g,answer,emit]
  simp only [program,if_pos v,pack_bit,decide_eq_true (show j%4<4 by omega),Bool.true_and,
    if_neg (show 1+i≠0 by omega),show 1+i-1=i by omega]
  split
  · rfl
  rw [inactiveProgram]

theorem signal (r : Source) (m j : Nat) (w : Word) (i : Nat)
    (a : i<span (emit r j w)) :
    let v := emit r j w
    read (state r m j w) (1+(5*i+3))=decide (i<v.length) ∧
      read (state r m j w) (1+(5*i+4))=v[i]?.getD false := by
  have := fits r j w
  rw [line _ _ _ _ _ (by omega),line _ _ _ _ _ (by omega)]
  simp only [coil,show (5*i+3)/5=i by omega,show (5*i+3)%5=3 by omega,
    show (5*i+4)/5=i by omega,show (5*i+4)%5=4 by omega,true_and]

end Rule30.HeadRom
