import Rule30.TrackPairReadSnapshotEdge

/-! An alternative finite encoding for a reader with no clock,
no initial width and no absolute coordinates. Prepend one leftmost
live site. The width now gives a virtual tick with the same low
strobe bits through the input terminator. The padding cannot affect
any cell in that suffix, regardless of elapsed time. -/
namespace Rule30.TrackPairRead.Snapshot.Width
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (panel)
open TrackFlag.Glide (P pos)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1800000

def blocks (w : Word) := 16*height w.length
def lead (p : CTS.Program) (w : Word) := P p*blocks w
def west (p : CTS.Program) (w : Word) : Int := -2-2*↑(lead p w)
def padded (p : CTS.Program) (w : Word) : Row := fun i =>
  if i=west p w then true else (Queue.code p).row w i

theorem room (p : CTS.Program) (w : Word) : west p w<Queue.start p w := by
  have h : Queue.body w<height w.length := Queue.bounded _
  have a : Queue.launch 0 w<blocks w := by
    rw [Queue.formula,Nat.pow_zero,Nat.one_mul,blocks]
    omega
  have b : (panel p).P*Queue.launch 0 w<lead p w := Nat.mul_lt_mul_of_pos_left a (pos p)
  unfold west Queue.start Queue.stamp
  omega

theorem left (p : CTS.Program) (w : Word) : Center.Edge (padded p w) (west p w) := by
  refine ⟨by simp [padded],?_⟩
  intro i l
  rw [padded,if_neg (by omega),Queue.encoded]
  exact Queue.outside p w _ (.inl (Int.lt_trans l (room p w)))

theorem protectedSuffix (p : CTS.Program) (w : Word) (t : Nat) (j : Int) (l : west p w<j) :
    frame (padded p w) t j=frame ((Queue.code p).row w) t j := by
  apply Pulse.cone
  intro i h _
  rw [padded,if_neg (by omega)]

theorem right (p : CTS.Program) (w : Word) (t : Nat) :
    rightmost (run (padded p w) t) (Queue.stop p+t) := by
  have g : west p w<Queue.stop p := by unfold west Queue.stop;omega
  constructor
  · exact (protectedSuffix p w t _ g).trans (rim p w t).1
  intro j l
  have h := protectedSuffix p w t (j-↑t) (by omega)
  rw [frame,frame,Int.sub_add_cancel] at h
  exact h.trans ((rim p w t).2 j l)

/-- In the original encoding the starting width is needed if only
width is supplied. Both extremal sites are genuinely occupied. -/
theorem unpadded (p : CTS.Program) (w : Word) (t : Nat) :
    Center.Edge (run ((Queue.code p).row w) t) (Queue.start p w-t) ∧
    rightmost (run ((Queue.code p).row w) t) (Queue.stop p+t) := by
  refine ⟨Center.Edge.after ?_ t,rim ..⟩
  rw [Queue.encoded,Queue.prepared]
  have b : Center.Edge (run (panel p).e.seed (Queue.stamp p w)) (0-↑(Queue.stamp p w)) :=
    (panel p).e.start.after _
  unfold Queue.start
  constructor
  · rw [frame,show -2*↑(Queue.stamp p w)+↑(Queue.stamp p w)=(0:Int)-↑(Queue.stamp p w) by omega]
    exact b.1
  intro i l
  exact b.2 _ (by omega)

def code (p : CTS.Program) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := west p
  data w := List.ofFn fun i : Fin (Queue.stop p+1-west p w).toNat => padded p w (west p w+↑i.val)

theorem encoded (p : CTS.Program) (w : Word) : (code p).row w=padded p w := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i h
    rw [(left p w).2 _ h]
    simp [Watched.code,Period.read]
  split
  · rw [show west p w+↑(i-west p w).toNat=i by omega]
  have a := (right p w 0).2 i (by omega)
  rw [run] at a
  rw [a]
  simp [Watched.code,Period.read]

/-- The finite newest row, supplied from right to left. -/
def crop (x : Row) (a b : Int) : Word :=
  List.ofFn fun k : Fin (b-a+1).toNat => x (b-↑k.val)

def extract (p : CTS.Program) (bits : Word) : Row := fun j =>
  if h : Queue.stop p-j≥0 ∧ (Queue.stop p-j).toNat<bits.length then
    bits[(Queue.stop p-j).toNat]'(h.2)
  else false

def virtual (p : CTS.Program) (bits : Word) := (bits.length-(Queue.stop p).toNat-3)/2

def newest (p : CTS.Program) (w : Word) (t : Nat) :=
  crop (run ((code p).row w) t) (west p w-t) (Queue.stop p+t)

theorem clockless (p : CTS.Program) (w : Word) (t : Nat) :
    virtual p (newest p w t)=t+lead p w := by
  simp only [virtual,newest,crop,List.length_ofFn,west,Queue.stop]
  omega

theorem relative (p : CTS.Program) (w : Word) (t : Nat) :
    extract p (newest p w t)=frame (padded p w) t := by
  funext i
  simp only [extract,newest,crop,List.length_ofFn,List.getElem_ofFn,encoded,frame]
  split
  · rw [show Queue.stop p+↑t-↑(Queue.stop p-i).toNat=i+↑t by omega]
  symm
  by_cases a : Queue.stop p<i
  · exact (right p w t).2 _ (by omega)
  exact ((left p w).after t).2 _ (by omega)

end Rule30.TrackPairRead.Snapshot.Width
