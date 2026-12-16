import Rule30.QueueVetoWindowStore

/-! The input uses each bit and its complement in separate passes.
The first group's productive writes put the one at position
1 + 2r. The second group fixes the total space consumed. At the
next sweep that position, not a supplied branch, selects the rule. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192

def pairs : Word → Tiles
  | [] => []
  | b::w => let t : Tile := if b then .low else .blank
            t::t::pairs w

def invert (w : Word) := w.map (!·)
def seed (w : Word) := [.low]++pairs w++[.one]++pairs (invert w)++
  List.replicate (2*w.length+3) .low++save w
def phase (w : Word) : Tile := if odd (total w) then .recur else .one
def middle (w : Word) := List.replicate (total w/2) Tile.blank++[phase w]++
  List.replicate (w.length+1-total w/2) .blank++again w
def generated (w : Word) := reply (phase w)++data w
def source (w : Word) := read (seed w)
def input (w : Word) := Siren.encode (source w)
def start (w : Word) := CTS.initial tag.prog (source w)
def current (w : Word) := state program (input w)
def initialSize (n : Nat) := 26*n+5
def nextSize (n : Nat) := 6*n+2
def pass (n : Nat) := 16*initialSize n
def index (n : Nat) := pass n+16*nextSize n

theorem both (w : Word) : total w+total (invert w)=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show invert (a::w)=(!a)::invert w from rfl,total,total,List.length_cons]
    cases a <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem zeroPlus (n m : Nat) : zeros (n+m)=zeros n++zeros m :=
  by
    unfold zeros
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem pairCount (w : Word) :
    (pairs w).length=2*w.length ∧ emit (pairs w)=zeros (2*total w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    constructor
    · rw [pairs,List.length_cons,List.length_cons,List.length_cons,ih.1];omega
    rw [pairs,total,Nat.mul_add,zeroPlus]
    change reply _++(reply _++emit (pairs w))=_
    rw [ih.2]
    cases a <;> rfl

theorem lows (m : Nat) : emit (List.replicate m .low)=zeros m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,zeros,List.replicate_succ]
    change false::emit (List.replicate m .low)=_
    rw [ih];rfl

theorem blanks (m : Nat) :
    read (List.replicate m .blank)=zeros (4*m) ∧ emit (List.replicate m .blank)=[] := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [List.replicate_succ,Nat.mul_succ,Nat.add_comm (4*m),zeroPlus]
    change zeros 4++read (List.replicate m .blank)=_ ∧ emit (List.replicate m .blank)=_
    rw [ih.1,ih.2];exact ⟨rfl,rfl⟩

theorem counts (w : Word) : (seed w).length=initialSize w.length ∧
    (middle w).length=nextSize w.length := by
  have h := Parity.bounded w
  simp only [seed,middle,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,(pairCount _).1,(sizes w).1,(sizes w).2.1]
  rw [invert,List.length_map]
  unfold initialSize nextSize;omega

theorem places (w : Word) : emit (seed w)=read (middle w) := by
  simp only [seed,middle,emitAppend,readAppend,(blanks _).1,lows,(pairCount _).2,(store w).1]
  rw [show read [phase w]=text (phase w) from List.append_nil _,
      show emit [Tile.low]=zeros 1 from rfl,show emit [Tile.one]=true::zeros 3 from rfl]
  have e : text (phase w)=
      zeros (1+2*(total w%2))++(true::zeros (2-2*(total w%2))) := by
    unfold phase odd
    by_cases g : total w%2=1
    · rw [g];rfl
    rw [show total w%2=0 by omega];rfl
  rw [e]
  simp only [List.append_assoc,List.cons_append]
  have m (i j : Nat) (v : Word) : zeros i++(zeros j++v)=zeros (i+j)++v := by
    rw [zeroPlus,List.append_assoc]
  rw [m 1,m 3,m (3+_),m (4*_),m (2-_)]
  have h := both w
  rw [show 1+2*total w=4*(total w/2)+(1+2*(total w%2)) by omega]
  rw [show 3+2*total (invert w)+(2*w.length+3)=
      2-2*(total w%2)+4*(w.length+1-total w/2) by omega]

theorem writes (w : Word) : emit (middle w)=generated w := by
  simp only [middle,emitAppend,(blanks _).2,(store w).2,List.nil_append]
  rw [show emit [phase w]=reply (phase w) from List.append_nil _,List.append_nil];rfl

theorem pair (w : Word) : current w (pass w.length)=block (read (middle w)) := by
  rw [pass,←(counts w).1,←places]
  exact sweep (seed w)

theorem chosen (w : Word) : current w (index w.length)=block (generated w) := by
  rw [index,current,state,plus]
  change after (current w (pass w.length)) _=_
  rw [pair,←(counts w).2,sweep,writes]

end Rule30.QueueVeto.Window
