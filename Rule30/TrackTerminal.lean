import Rule30.DoubleRelayBobbinTrackLatchOrderGuard
import Rule30.DoubleRelayBobbinTrackLatchScript
import Rule30.CompassQueueEncoding

/-! Listen to every Queue pop, including the internal pops that find
the far end during an append. Two views of the same observations are
useful. In the first view each pop supplies its empty flag. In the
second view every data tap supplies its raw bit, with no delimiters. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open CTS (Program Config)
set_option Elab.async false

inductive View
  | empty
  | raw
deriving DecidableEq

def digit : View → Bool → Word
  | .empty,_ => [false]
  | .raw,true => [false]
  | .raw,false => [true,false]

def mark : View → Word
  | .empty => [true]
  | .raw => [true,true]

def digits (v : View) (u : Word) := u.flatMap (digit v)

def reply (v : View) : Option Bool → Word
  | none => mark v
  | some b => digit v b

def gap : View → Nat
  | .empty => 14
  | .raw => 27

def Hit (v : View) (w : Word) (i : Nat) :=
  w[i]?=some true ∧ (v=.raw → w[i+1]?=some true)

def Report (v : View) (w : Word) (i : Nat) :=
  Hit v w i ∧ Hit v w (i+gap v)

variable {p : Program} {v : View} {w u : Word} {i j : Nat}

theorem Hit.right (u : Word) (h : Hit v w i) : Hit v (u++w) (u.length+i) := by
  unfold Hit
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega),show u.length+i+1-u.length=i+1 by omega]
  exact h

theorem Hit.tail (h : Hit v (u++w) i) (l : u.length≤i) : Hit v w (i-u.length) := by
  unfold Hit at h
  rw [List.getElem?_append_right l,List.getElem?_append_right (by omega),
    show i+1-u.length=i-u.length+1 by omega] at h
  exact h

theorem Hit.first (b : Bool) (h : Hit v (digit v b++w) i) : (digit v b).length≤i := by
  cases v <;> cases b <;> rcases i with _|(_|i) <;>
    simp [digit,Hit] at h ⊢ <;> omega

theorem Hit.after (x : Word) (h : Hit v (digits v x++w) i) : (digits v x).length≤i := by
  induction x generalizing i with
  | nil => exact Nat.zero_le _
  | cons b x ih =>
    have a : digits v (b::x)=digit v b++digits v x := List.flatMap_cons
    rw [a,List.append_assoc] at h
    have e := Hit.first b h
    have d := ih (h.tail e)
    rw [a,List.length_append]
    omega

theorem Report.right (u : Word) (h : Report v w i) : Report v (u++w) (u.length+i) :=
  ⟨h.1.right u,by rw [Nat.add_assoc];exact h.2.right u⟩

theorem Report.tail (h : Report v (u++w) i) (l : u.length≤i) :
    Report v w (i-u.length) := by
  refine ⟨h.1.tail l,?_⟩
  rw [show i-u.length+gap v=i+gap v-u.length by omega]
  exact h.2.tail (by omega)

def written (c : Config p) := if c.tape.headD false then p.rules c.phase else []

theorem shifted (c : Config p) : (CTS.next c).tape=c.tape.drop 1++written c := by
  unfold CTS.next written
  cases e : c.tape with
  | nil => rw [e];rfl
  | cons b u => cases b <;> simp

def portion (v : View) (c : Config p) :=
  if written c=[] then digits v (c.tape.take 1) else digits v c.tape++mark v

def trace (v : View) (c : Config p) : Nat → Word
  | 0 => []
  | n+1 => portion v c++trace v (CTS.next c) n

theorem trace_add (v : View) (c : Config p) (n k : Nat) :
    trace v c (n+k)=trace v c n++trace v (iterateSource CTS.next c n) k := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,trace,ih,trace,iterateSource,List.append_assoc]

theorem before (v : View) (c : Config p) (n i : Nat) (h : Hit v (trace v c n) i) :
    (digits v c.tape).length≤i := by
  induction n generalizing c i with
  | zero => simp [trace,Hit] at h
  | succ n ih =>
    rw [trace,portion] at h
    split at h
    · rename_i e
      have a := h.after _
      have b := ih _ _ (h.tail a)
      rw [shifted,e,List.append_nil] at b
      have d : digits v (c.tape.take 1)++digits v (c.tape.drop 1)=digits v c.tape := by
        rw [digits,digits,←List.flatMap_append,List.take_append_drop];rfl
      rw [←d,List.length_append]
      omega
    rw [List.append_assoc] at h
    exact h.after _

end Rule30.TrackTerminal
