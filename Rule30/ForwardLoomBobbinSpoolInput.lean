import Rule30.ForwardLoomBobbinSpoolRun

/-! Six X/Y records encode each single FIFO residue independently.
The entire stock can thus be a repetition of one raw binary block.
The only final framing is XXX and one zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Logic (bit)

def card (r : Digit) : Word :=
  let k := (r.val+3)%5
  List.replicate k false ++ true::List.replicate (5-k) false
def pack (w : Tape) := w.flatMap card
def stream (w : Tape) := (pack w).flatMap bit
def endPiece := [false,false,false]
def input (w : Tape) := load (pack w++endPiece)
def board (u v : Tape) (n : Nat) := input (span u v++reserve n)
def tape (x : Word) (n : Nat) := read x (stamp x (2+n))

theorem one (r : Digit) : (card r).length=6 ∧ count 1 (card r)=⟨1,[r]⟩ := by
  decide +revert +kernel

theorem installed (w : Tape) : count 1 (pack w)=⟨1,w⟩ := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [pack,List.flatMap_cons,←pack,count.append,(one _).2,ih]
    rfl

theorem sizePack (w : Tape) : (pack w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [pack,List.flatMap_cons,←pack,List.length_append,(one _).1,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem sizeStream (w : Tape) : (stream w).length=30*w.length := by
  have l := load.length (pack w)
  rw [load,List.length_append,List.length_cons,List.length_nil,sizePack] at l
  unfold stream
  omega

theorem join (u v : Tape) : stream (u++v)=stream u++stream v := by
  simp only [stream,pack,List.flatMap_append]

theorem copies (m : Nat) :
    stream (rep core m)=(List.replicate m (stream core)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep,join,ih,List.replicate_succ,List.flatten_cons]

theorem raw (u v : Tape) (n : Nat) :
    board u v n=stream u++stream core++stream v++
      (List.replicate (5^(4*n)-1) (stream core)).flatten++load endPiece := by
  rw [board,input,load,List.flatMap_append,←stream,span,reserve,Action.inv,
    join,join,join,copies,load,List.append_assoc]

theorem launch (w : Tape) (m : Nat) : tape (input w) m=turns ⟨4,w⟩ m := by
  rw [tape,exact,turns.add,input,transduction,count.append,installed]
  change turns ⟨4,w++[]⟩ m=_
  rw [List.append_nil]

variable {u v t : Tape} {n k : Nat}

theorem Ready.source (g : Ready t n) (a : safe false u) (b : safe true v) (l : k≤n) :
    tape (input (span u v++t)) (4*k)=view u v t k := by
  rw [launch]
  exact g.run a b l

theorem growing (a : safe false u) (b : safe true v) (l : k≤n) :
    tape (board u v n) (4*k)=view u v (reserve n) k :=
  (prepared n).source a b l

theorem blank (n : Nat) (l : k≤n) :
    tape (board [] [] n) (4*k)=view [] [] (reserve n) k :=
  growing rfl rfl l

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
