import Rule30.ForwardLoomRunnelWire

/-! Iterate the source substitution. Every generated symbol
acts on an incoming physical phase just as one direct instruction
would. The change of site 7 reports that symbol at every depth. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo.Depth (liftOne lift tree)

def inflate : Nat → Word → Word
  | 0,w => w
  | d+1,w => lift (inflate d w)
def piece (d : Nat) (b : Bool) := inflate d [b]
def width (d : Nat) := (piece d true).length
def initialPart (d : Nat) :=
  piece d true++piece d true++piece d true++piece d false++piece d true

theorem distribute (d : Nat) (u v : Word) :
    inflate d (u++v)=inflate d u++inflate d v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [inflate,ih,lift,List.flatMap_append];rfl

theorem compose (d n : Nat) (w : Word) : inflate (d+n) w=inflate d (inflate n w) := by
  induction d with
  | zero => rw [Nat.zero_add];rfl
  | succ d ih => rw [Nat.succ_add,inflate,ih,inflate]

theorem treeLaw (i d : Nat) : tree (i+d)=inflate d (tree i) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ,tree,ih,inflate]

theorem empty (d : Nat) : inflate d []=[] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [inflate,ih];rfl

theorem emit (d : Nat) (b : Bool) (w : Word) :
    inflate d (b::w)=piece d b++inflate d w := distribute _ [b] _

theorem low (d : Nat) : piece d false=[false] := by
  unfold piece
  induction d with
  | zero => rfl
  | succ d ih => rw [inflate,ih];rfl

theorem node (d : Nat) : piece (d+1) true=initialPart d++piece d true := by
  have e : inflate 1 [true]=[true,true,true,false,true,true] := rfl
  rw [piece,compose,e,emit,emit,emit,emit,emit,emit,empty,List.append_nil,initialPart]
  simp only [List.append_assoc]

theorem size (d : Nat) : width (d+1)=5*width d+1 := by
  unfold width
  rw [node,initialPart,low]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem length (d : Nat) : (initialPart d).length=4*width d+1 := by
  rw [initialPart,low,width]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem nonempty (d : Nat) : 0<width d := by
  cases d with
  | zero => decide
  | succ d => rw [size];omega

theorem law (d : Nat) (w : Word) (i : Phase) :
    execute (symbols (inflate d w)) i=execute (symbols w) i := by
  induction d with
  | zero => rfl
  | succ d ih => rw [inflate,replaces,ih]

theorem letter (d : Nat) (b : Bool) (i : Phase) :
    execute (symbols (piece d b)) i=move (digit b) i := by rw [piece,law];rfl

theorem zero (d : Nat) : execute (symbols (initialPart d)) 3=3 := by
  simp only [initialPart,symbolsAppend,append,letter]
  rfl

theorem swap (w : Word) (i : Phase) :
    execute (symbols w) (move .one i)=move .one (execute (symbols w) i) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have e : move (digit b) (move .one i)=move .one (move (digit b) i) :=
      (show ∀b i,move (digit b) (move .one i)=move .one (move (digit b) i) by decide) _ _
    rw [show symbols (b::w)=digit b::symbols w by rfl,cons,cons,e,ih]

theorem initial {r d : Nat} (l : r<d) : ∃w,piece d true=initialPart r++w := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show r+1≤d by omega)
  clear l
  subst d
  induction m with
  | zero => exact ⟨_,node _⟩
  | succ m ih =>
    obtain ⟨w,u⟩ := ih
    rw [Nat.add_succ,node,initialPart,u]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩

variable {x : Row} {w : Script} {d : Nat} {b : Bool} {i : Phase}
theorem Ready.command (g : Ready x (symbols (piece d b)++w) i) :
    Ready (run x (time (symbols (piece d b)))) w (move (digit b) i) := by
  have h := g.after
  rwa [letter] at h

theorem Ready.flips (g : Ready x (symbols (piece d b)++w) i) (h : i≠6) :
    (x 7 ^^ run x (time (symbols (piece d b))) 7)=b := by
  rw [show x 7=_ from g.sample 7 (by decide),
    show run x (time (symbols (piece d b))) 7=_ from g.command.sample 7 (by decide)]
  exact (pulse b i h).2

end Rule30.ForwardLoom.Runnel
