import Rule30.BobbinRelayRailTwinStageFiveEmit

/-!
Common certificate for a physical window with a known input, fixed
instruction bits and a variable-width output. The output consumes
the entire last r cells of the window. Every earlier cell outside
the window can be arbitrary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

structure Gate where
  left : Nat
  read : Nat
  width : Nat
  word : Nat
  write : Nat
  right : Nat
  past : Trace

namespace Gate

def size (g : Gate) := g.read+g.width
def offset (g : Gate) := g.size-g.write
def bits (g : Gate) := g.left + (g.word <<< g.read)
def packed (g : Gate) := Range.pack g.bits (g.size-2)
def load (g : Gate) (s : Tape) := Rec.concat g.word.testBit g.width (Repeat.unscan g.past s)

def Valid (g : Gate) :=
  2≤g.size ∧ g.write≤g.size ∧
  (∀i : Fin g.read,g.bits.testBit i.val=g.left.testBit i.val) ∧
  (∀i : Fin g.width,g.bits.testBit (g.read+i.val)=g.word.testBit i.val) ∧
  free (g.size-2) g.packed g.past.reverse=true ∧
  ∀i : Fin g.write, Range.readCell (forward g.packed g.past.length) (g.offset+i.val)=
    (g.right.testBit i.val,!g.right.testBit i.val)

theorem run {g : Gate} (ok : g.Valid) {x s : Tape} {n : Nat} (hn : 2≤n)
    (h : Window x n g.read g.left.testBit)
    (d : drop x (n+g.read)=g.load s) :
    Window (steps x g.past.length) (n+g.offset) g.write g.right.testBit ∧
    drop (steps x g.past.length) (n+g.size)=s := by
  obtain ⟨hl,hr,a,b,c,e⟩ := ok
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 j] at h d ⊢
  have l : g.size-2+2=g.size := by omega
  have w : Window x (j+2) (g.size-2+2) g.bits.testBit := by
    intro i hi
    by_cases lo : i<g.read
    · exact (h i lo).trans (a ⟨_,lo⟩).symm
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show g.read≤i by omega)
    have t : u<g.width := by rw [l] at hi;unfold size at hi;omega
    rw [←Nat.add_assoc]
    change drop x (j+2+g.read) u=_
    rw [d,load,Rec.concat,if_pos t]
    exact (b ⟨u,t⟩).symm
  have r := Range.inside w
  have m := free_ok r c
  constructor
  · intro i hi
    have u := forward_ok g.past.length r (g.offset+i) (by unfold offset;omega)
    change fits (Range.readCell (forward g.packed g.past.length) (g.offset+i)) _=true at u
    rw [e ⟨i,hi⟩] at u
    rw [Nat.add_assoc (j+2)]
    generalize (steps x g.past.length (j+2+(g.offset+i)))=q at u ⊢
    generalize g.right.testBit i=v at u ⊢
    cases v <;> cases q <;> first | rfl | contradiction
  unfold Future at m
  rw [l,List.length_reverse,List.reverse_reverse] at m
  rw [Repeat.before,m,size,←Nat.add_assoc,Rec.split,d,load,Rec.tail,Repeat.packed]

end Gate

def init (b : Bool) : State := if b then 2 else 3

def launch (b : Bool) : Gate :=
  ⟨b.toNat,1,6,0x1e,4,code (init b),digits "21"⟩

def first (v : Bool) (a : State) : State :=
  if v then f 2 1 0 4 3 a else f 4 1 2 3 0 a
def second := f 4 1 2 3 0
def payload := f 3 2 2 4 2
def out (a : State) := a==3

def prepare (a : State) (v : Bool) : Gate :=
  ⟨code a,4,18,0x2fe6e+v.toNat,4,code (first v a),digits "212121021212"⟩

def ready (a : State) : Gate :=
  ⟨code a,4,17,0x81c8,4,code (second a),digits "21212102121"⟩

def output (a : State) : Gate :=
  ⟨code a,4,24,0x431f17,5,code (payload a)+16*(out a).toNat,digits "212121202022121"⟩

theorem launch_ok (b : Bool) : (launch b).Valid := by unfold Gate.Valid;decide +revert +kernel
theorem prepare_ok (a : State) (v : Bool) : a≠1 → (prepare a v).Valid := by
  unfold Gate.Valid;decide +revert +kernel
theorem ready_ok (a : State) : a≠1 → (ready a).Valid := by unfold Gate.Valid;decide +revert +kernel
theorem output_ok (a : State) : (output a).Valid := by unfold Gate.Valid;decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
