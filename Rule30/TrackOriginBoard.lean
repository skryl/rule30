import Rule30.TrackOriginHeader

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

def age (p : CTS.Program) (w : Word) :=
  (board p w).P * launch 0 w + 1

def startAt (p : CTS.Program) (w : Word) := -2*(age p w:Int)
def endAt (p : CTS.Program) (w : Word) : Int := (tag p w).length+1

def slice (p : CTS.Program) (w : Word) :=
  List.ofFn fun i : Fin (endAt p w+1-startAt p w).toNat =>
    (board p w).deck 0 w (startAt p w+↑i.val)

def encoding (p : CTS.Program) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := startAt p
  data := slice p

theorem blank (p : CTS.Program) :
    (encoding p).left.bits=[false] ∧ (encoding p).right.bits=[false] := ⟨rfl,rfl⟩

theorem prepared (p : CTS.Program) (w : Word) :
    (board p w).deck 0 w=frame (root p w) (age p w) :=
  (board p w).fromSeed _

theorem outside (p : CTS.Program) (w : Word) (i : Int)
    (h : i<startAt p w ∨ endAt p w<i) : (board p w).deck 0 w i=false := by
  rw [prepared,frame]
  rcases h with a|a
  · apply ((ready p w).1.after _).2
    unfold startAt at a
    omega
  apply endsAt (tail p w)
  unfold endAt at a
  omega

theorem installed (p : CTS.Program) (w : Word) :
    (encoding p).row w=(board p w).deck 0 w := by
  funext i
  rw [Encoding.row]
  change (if i<startAt p w then Watched.code.right.read (startAt p w-i-1).toNat else
    let k := (i-startAt p w).toNat
    if h : k<(slice p w).length then (slice p w).get ⟨k,h⟩
    else Watched.code.right.read (k-(slice p w).length))=(board p w).deck 0 w i
  split
  · rename_i h
    rw [outside _ _ _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [slice,List.get_eq_getElem,List.getElem_ofFn]
    rw [show startAt p w+↑(i-startAt p w).toNat=i by omega]
  rename_i h
  simp only [slice,List.length_ofFn] at h
  rw [outside _ _ _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem independent (m : Match (frame ((encoding p).row u) s) (frame ((encoding p).row v) t) d) :
    u=v ∧ s=t ∧ d=0 := by
  rw [installed,installed,prepared,prepared,←Ruler.add,←Ruler.add] at m
  obtain ⟨rfl,a,b⟩ := unique m
  exact ⟨rfl,by omega,b⟩

theorem disjoint (m : Match (run ((encoding p).row u) s) (run ((encoding p).row v) t) d) :
    u=v ∧ s=t ∧ d=0 := by
  have r : Match (frame ((encoding p).row u) s) (frame ((encoding p).row v) t) (s+d-t) := by
    intro i
    rw [frame,frame,m,show i+↑s+d=i+(↑s+d-↑t)+↑t by omega]
  obtain ⟨q,a,b⟩ := independent r
  exact ⟨q,a,by omega⟩

end Rule30.TrackOrigin
