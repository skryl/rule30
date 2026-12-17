import Rule30.PentaTollEastStrikeGridFifoCadenceScale

/-! Recover the actual tape from any sufficiently long prefix of
the literal eastern data. Remove only the eastern blank, the final
high, the fixed table, the two-bit start and the alignment padding. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Track.Latch.Fixed (word)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

def table (P : Word) := Queue.data (Track.Latch.table P)
def amount (m : Nat) := 2+(room m+12)+(table Track.Latch.Fixed.P).length+1

def unpad (v : Word) := v.dropWhile (!·)
def unpack (P v : Word) :=
  let body := ((unpad v.reverse).drop (1+(table P).length)).reverse
  (unpad (body.drop 2)).drop 1

theorem strip (w : Word) (m : Nat) :
    unpad (List.replicate m false++true::w)=true::w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem trimmed (w u : Word) (m : Nat) :
    ((unpad ((w++u++[true])++List.replicate m false).reverse).drop (1+u.length)).reverse=w := by
  rw [List.reverse_append,List.reverse_replicate,List.reverse_append,show [true].reverse=[true] by rfl,
    List.singleton_append,strip,List.reverse_append,show 1+u.length=u.length+1 by omega,
    List.drop_succ_cons,←List.length_reverse (as:=u),List.drop_left,List.reverse_reverse]

theorem recovered (P w : Word) (m : Nat) :
    unpack P (payload P w++List.replicate m false)=w := by
  rw [unpack,literal]
  dsimp only [table]
  rw [trimmed]
  change (unpad (TrackUniform.pack w)).drop 1=w
  rw [TrackUniform.pack,strip]
  rfl

theorem padded (u : Word) (l : Nat) (h : u.length≤l) :
    clip (fun j => u[j]?.getD false) l=u++List.replicate (l-u.length) false := by
  unfold clip
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,List.length_replicate];omega
  intro i a b
  simp only [List.getElem_ofFn]
  by_cases e : i<u.length
  · rw [List.getElem_append_left e,List.getElem?_eq_getElem e]
    rfl
  rw [List.getElem_append_right (by omega),List.getElem_replicate,
    List.getElem?_eq_none (by omega)]
  rfl

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem width (m : Nat) (h : Entry.border p s≤m) :
    (payload Track.Latch.Fixed.P (word p s)).length≤amount m := by
  rw [literal,amount,table,List.length_append,List.length_append,List.length_append,
    List.length_singleton,show [true,false].length=2 from rfl]
  have := (TrackUniform.size (word p s)).2.1
  have := size p s m h
  omega

theorem captured (m : Nat) (h : Entry.border p s≤m) :
    unpack Track.Latch.Fixed.P (clip (fun j => (fixedBoard p s).x (8+↑j)) (amount m))=word p s := by
  let u := payload Track.Latch.Fixed.P (word p s)
  have a : (fun j : Nat => (fixedBoard p s).x (8+↑j))=(fun j : Nat => u[j]?.getD false) := by
    funext j
    dsimp only [fixedBoard,board,image]
    rw [east fixed _ _ (by omega),show (8+(j:Int)-8).toNat=j by omega]
  rw [a,padded u _ (width p s m h)]
  exact recovered _ _ _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
