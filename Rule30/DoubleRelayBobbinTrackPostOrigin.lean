import Rule30.DoubleRelayBobbinTrackPostSignal

/-! Remove all instance data from the listener. The initial alignment
places the final high of the literal header 164+length sites west of
the origin. Its causal front transmits the length on a blank east. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope.Origin
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open TrackUniform (pad pack)
open TrackOrigin (root tag)
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def blank : Row := fun _=>false
def last (P : Word) (n : Nat) :=
  39+(tag (Latch.table P) (pack (List.replicate n false))).length
def lag (P : Word) (n : Nat) := last P n+n
def board := view (row h) (164+↑(lag P w.length))
def entry (n i : Nat) := 41+(22-n%12)%12+i

theorem quiet (t : Nat) : run blank t=blank := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem width (P w : Word) :
    last P w.length=39+(tag (Latch.table P) (pack w)).length := by
  simp only [last,tag,pack,pad,List.length_cons,List.length_append,List.length_replicate]

theorem initial (j : Int) (l : 38≤j) :
    row h j=root (Latch.table P) (pack w) (j-38) := by
  rw [literal h j l,TrackUniform.row,TrackOrigin.literalRow]

theorem final_bit :
    row h (last P w.length)=true ∧ ∀j>↑(last P w.length),row h j=false := by
  rw [width]
  constructor
  · rw [initial h _ (by omega),show (↑(39+(tag (Latch.table P) (pack w)).length:Nat):Int)-38=
        ↑(tag (Latch.table P) (pack w)).length+1 by omega]
    exact TrackOrigin.endBit _ _
  intro j l
  rw [initial h j (by omega)]
  exact TrackOrigin.tail _ _ _ (by omega)

theorem input (i : Nat) (e : i<w.length) : row h (entry w.length i)=w[i] := by
  let k := pad w+1+i
  have l : k+1<(tag (Latch.table P) (pack w)).length := by
    simp only [k,tag,pack,List.length_cons,List.length_append,List.length_replicate]
    omega
  have z : (↑(entry w.length i):Int)-38=↑(k+1:Nat)+1 := by unfold entry k pad;omega
  rw [initial h _ (by unfold entry;omega),z,TrackOrigin.tagBit _ _ _ l]
  have g : k<(pack w).length := by
    simp only [k,pack,List.length_cons,List.length_append,List.length_replicate];omega
  have m : (List.replicate (pad w) false).length≤k := by rw [List.length_replicate];unfold k;omega
  simp only [tag,List.getElem_cons_succ,List.getElem_append_left g]
  simp only [pack,List.getElem_append_right m]
  simp only [List.length_replicate,show k-pad w=i+1 by unfold k;omega,List.getElem_cons_succ]

theorem front : Rightmost (board h) blank (-↑(164+w.length:Nat)) := by
  obtain ⟨a,b⟩ := final_bit h
  constructor
  · rw [board,view,lag,show (164:Int)+↑(last P w.length+w.length:Nat)+
        -↑(164+w.length:Nat)=↑(last P w.length) by omega,a]
    exact (by decide : true ≠ false)
  intro j l
  rw [board,view,lag,b _ (by omega)]
  rfl

theorem high :
    (∀i<164+w.length,trace (board h) 0 i=false) ∧ trace (board h) 0 (164+w.length)=true := by
  constructor
  · intro i l
    rw [trace,((front h).after i).2 _ (by omega),quiet]
    rfl
  have a := ((front h).after (164+w.length)).1
  rw [show -(↑(164+w.length:Nat):Int)+↑(164+w.length:Nat)=0 by omega,quiet] at a
  exact (show ∀a : Bool,a≠false → a=true by decide) _ a

theorem count {n : Nat} {s : Nat → Bool} (e : ∀i≤n,s i=trace (board h) 0 i) :
    Odometer.first s n=min n (164+w.length) := by
  obtain ⟨a,b,c⟩ := Odometer.first_spec s n
  have g := high h
  by_cases l : Odometer.first s n<164+w.length
  · have m := c ((e _ a).trans (g.1 _ l))
    omega
  by_cases u : 164+w.length<Odometer.first s n
  · have f : s (164+w.length)=false := b _ u
    rw [e _ (by omega),g.2] at f
    contradiction
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope.Origin
