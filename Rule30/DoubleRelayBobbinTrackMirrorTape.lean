import Rule30.DoubleRelayBobbinTrackMirrorPacket

/-! An exact decomposition of the eight-rule input with the same exchange in both banks. Only the two counter values vary. All control, marker and script records remain fixed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Latch.Script (alphabet controller)

def lead := Weave.input (Latch.panel alphabet controller [] ++ block (.cell true X))
def middle := divider.flatMap packet
def rear := (Y::fixed true).flatMap packet ++ Weave.input (block .last)
def runs (x y : Nat) := pair (packet X) (packet Y) (extra x) (extra y)

theorem expand (u : List Letter) :
    Weave.input (Latch.input alphabet controller (X::u))=
      lead ++ u.flatMap packet ++ Weave.input (block .last) := by
  rw [Latch.input,Latch.framed,mark,Latch.body,Alphabet.tape,List.flatMap_append,
    List.flatMap_cons,List.flatMap_singleton,List.flatMap_map]
  change Weave.input (Latch.panel alphabet controller [] ++
    ((block (.cell true X) ++ u.flatMap (fun a => block (.cell false a))) ++ block .last))=_
  rw [lead,encoded_append,encoded_append,encoded_append,encoded_append]
  have m : Weave.input (u.flatMap (fun a => block (.cell false a)))=u.flatMap packet := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [List.flatMap_cons,encoded_append,ih];rfl
  rw [m]
  simp only [List.append_assoc]

theorem repeats (n : Nat) (a : Letter) :
    (List.replicate n a).flatMap packet=copies (packet a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih,copies]

theorem form (x y : Nat) :
    tape x y=lead ++ runs x y ++ middle ++ runs x y ++ rear := by
  rw [tape,Latch.Script.tape,Latch.Script.word,split,expand]
  simp only [variablePart,runs,pair,middle,rear,List.flatMap_append,repeats,List.append_assoc]

theorem increasing {a b : Nat} (l : a≤b) : extra a≤extra b :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) l) _

theorem enough (k : Nat) : k≤(packet X).length*extra k := by
  have h : k<2^k := Nat.lt_two_pow_self
  exact Nat.le_trans (show k≤extra k by unfold extra;omega) (Nat.le_mul_of_pos_left _ width)

theorem before {a b k : Nat} (l : a≤b) (g : k≤a) :
    (tape b a).take k=(tape a b).take k := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (increasing l)
  have f : k≤(lead++copies (packet X) (extra a)).length := by
    rw [List.length_append,copy_length]
    have := enough a
    omega
  rw [form,form,runs,runs,pair,pair,e,copy_add (packet X)]
  simp only [List.append_assoc]
  rw [←List.append_assoc lead (copies (packet X) (extra a)),
    ←List.append_assoc lead (copies (packet X) (extra a)),
    List.take_append_of_le_length f,List.take_append_of_le_length f]

def shade (n : Nat) := loss (packet X) (packet Y) (extra n)

theorem balance_tapes {a b M : Nat} (l : a≤b) (e : shade a%M=shade b%M) :
    Matches M (tape b a) (tape a b) := by
  have m := exchange directed (increasing l) e
  rw [form,form]
  exact ((((Matches.refl M lead).join m).join (Matches.refl M middle)).join m).join
    (Matches.refl M rear)

end Rule30.DoubleRelay.Bobbin.Track.Mirror
