import Rule30.TrackOriginWalk

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

/-- No advance simulation at installation. The first two cells are
10, followed by the actual input, the program header and a high. -/
def literal (p : CTS.Program) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := fun _ => 0
  data := fun w => true::(tag p w++[true])

theorem compact (p : CTS.Program) (w : Word) :
    (literal p).left.bits=[false] ∧ (literal p).right.bits=[false] ∧
    (literal p).data w=[true,false]++w++data p++[true] := by
  simp [literal,tag,Watched.code]

theorem literalRow (p : CTS.Program) (w : Word) : (literal p).row w=root p w := by
  funext i
  let a := tag p w
  rw [Encoding.row]
  change (if i<0 then Watched.code.right.read (0-i-1).toNat else
    let k := (i-0).toNat
    if h : k<(true::(a++[true])).length then (true::(a++[true])).get ⟨k,h⟩
    else Watched.code.right.read (k-(true::(a++[true])).length))=root p w i
  split
  · rename_i h
    rw [(ready p w).1.2 i h]
    simp [Watched.code,Period.read]
  rename_i h
  rw [Int.sub_zero]
  dsimp only
  split
  · rename_i e
    have t : i=(i.toNat:Int) := by omega
    generalize g : i.toNat=k at *
    subst i
    cases k with
    | zero => exact (ready p w).1.1.symm
    | succ k =>
      simp only [List.get_eq_getElem,List.getElem_cons_succ,Int.natCast_succ]
      simp only [List.length_cons,List.length_append,List.length_nil] at e
      by_cases l : k<a.length
      · rw [List.getElem_append_left l,tagBit p w k l]
      have v : k=a.length := by omega
      subst k
      rw [List.getElem_append_right (Nat.le_refl _),endBit]
      simp
  rename_i e
  simp only [List.length_cons,List.length_append,List.length_nil] at e
  have l : (↑a.length:Int)+1<i := by omega
  rw [tail p w i l]
  simp [Watched.code,Period.read]

theorem neverMeet (m : Match (run ((literal p).row u) s) (run ((literal p).row v) t) d) :
    u=v ∧ s=t ∧ d=0 := by
  rw [literalRow,literalRow] at m
  obtain ⟨e,f,g⟩ := separate (ready _ _) (ready _ _) m
  exact ⟨recover g,e,f⟩

theorem forward (p : CTS.Program) (w : Word) :
    frame ((literal p).row w) (age p w)=source p w := by
  rw [literalRow,source,installed,prepared]

def dates (p : CTS.Program) (w : Word) (k : Nat) :=
  age p w+pulse p w.length (source p w) k

theorem genuine (h : line p w k≠[]) :
    run ((literal p).row w) (dates p w k)
      (site p w.length (source p w) k+↑(age p w))=heads p w k := by
  rw [←cell _ _ h]
  let i := (reference (size p w.length) (source p w)).tap (3*k+1)
  have g := congrFun (Ruler.add ((literal p).row w) (age p w)
    (pulse p w.length (source p w) k)) i
  rw [forward] at g
  unfold frame at g
  rw [show i+↑(age p w+pulse p w.length (source p w) k)=
    i+↑(pulse p w.length (source p w) k)+↑(age p w) by omega] at g
  exact g

end Rule30.TrackOrigin
