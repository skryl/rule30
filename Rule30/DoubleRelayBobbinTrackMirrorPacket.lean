import Rule30.DoubleRelayBobbinTrackMirrorRuns

/-! The two varying runs in each bank of the actual compiler. Remove one fixed X on the left and one fixed Y on the right. The earlier X record and later Y record differ only by translating the same payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Bobbin.Script (PC)
open Latch.Script (alphabet controller)

abbrev Letter := Bobbin.Script.Deck.Cell PC

def X : Letter := .plain .seek (.reg (some .X))
def Y : Letter := .plain .seek (.reg (some .Y))

def extra (n : Nat) := 2^n-1

def fixed (side : Bool) :=
  (Bobbin.Script.Deck.digits .Z 0 ++ Bobbin.Script.Deck.slots side
    (Track.Script.encode (Bobbin.Script.tape program))).map
    (Bobbin.Script.Deck.Cell.plain PC.seek)

def variablePart (x y : Nat) :=
  List.replicate (extra x) X ++ List.replicate (extra y) Y

theorem separate (side : Bool) (x y : Nat) :
    ((Bobbin.Script.Deck.bank side (Bobbin.Script.initial program (start x y))).map
      (Bobbin.Script.Deck.Cell.plain PC.seek)) =
        X::(variablePart x y ++ Y::fixed side) := by
  have a : 0<2^x := Nat.two_pow_pos _
  have b : 0<2^y := Nat.two_pow_pos _
  have e : List.replicate (2^x) X=X::List.replicate (extra x) X := by
    rw [←List.replicate_succ,extra,Nat.sub_add_cancel a]
  have h : List.replicate (2^y) Y=List.replicate (extra y) Y++[Y] := by
    rw [←List.replicate_succ',extra,Nat.sub_add_cancel b]
  change ((Bobbin.Script.Deck.digits .X x ++ Bobbin.Script.Deck.digits .Y y ++
    Bobbin.Script.Deck.digits .Z 0 ++
    Bobbin.Script.Deck.slots side (Track.Script.encode (Bobbin.Script.tape program))).map
      (Bobbin.Script.Deck.Cell.plain PC.seek))=_
  rw [List.append_assoc _ (Bobbin.Script.Deck.digits .Z 0),List.map_append,List.map_append,
    Bobbin.Script.Deck.digits,Bobbin.Script.Deck.digits,List.map_replicate,List.map_replicate]
  change List.replicate (2^x) X ++ List.replicate (2^y) Y ++ fixed side=_
  rw [e,h,variablePart]
  simp only [List.cons_append,List.append_assoc,List.nil_append]

def divider := Y::(fixed false ++ [.seam PC.seek,X])

theorem split (x y : Nat) :
    Latch.Script.cells program (start x y)=
    X::(variablePart x y ++ divider ++ variablePart x y ++ Y::fixed true) := by
  change ((Bobbin.Script.Deck.bank false (Bobbin.Script.initial program (start x y))).map
      (Bobbin.Script.Deck.Cell.plain PC.seek)) ++
    Bobbin.Script.Deck.Cell.seam PC.seek ::
    ((Bobbin.Script.Deck.bank true (Bobbin.Script.initial program (start x y))).map
      (Bobbin.Script.Deck.Cell.plain PC.seek))=_
  rw [separate,separate,divider]
  simp only [List.cons_append,List.append_assoc,List.nil_append]

def block (s : Sym Letter) :=
  (Latch.enlarge alphabet).block controller (Latch.bank alphabet controller) s

def packet (s : Letter) := Weave.input (block (.cell false s))

theorem directed : Fits (packet X) (packet Y) := by
  let a := Latch.enlarge alphabet
  let L := 16*a.B
  let x := a.place (.cell false X)
  let y := a.place (.cell false Y)
  have z : y<L := by
    have e : y<a.B/2 := a.inside _
    unfold L
    omega
  exact translate _ (a:=x) (b:=y) (L:=L) (by decide) (Nat.le_of_lt z)

theorem width : 1≤(packet X).length := by
  let a := Latch.enlarge alphabet
  have z := a.base
  rw [packet,Weave.length,block,Alphabet.block_length]
  have e := width_lo controller a.B (by exact (by simp : Sym.cell false X≠.junk))
  change 16*a.B≤Track.width controller (Latch.enlarge alphabet).B (.cell false X) at e
  omega

end Rule30.DoubleRelay.Bobbin.Track.Mirror
