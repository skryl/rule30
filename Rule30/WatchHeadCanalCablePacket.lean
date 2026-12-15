import Rule30.WatchHeadCanalCableResult

/-! A second Encoding for the remote end alone. Every transmission
uses the very same cold period-28 tail and the same blank right tail.
The finite patch bounds depend only on the input length. -/
namespace Rule30.SparseTag.Tide.Fixed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open ForwardLoom.Scale (detector)

def leftEdge (N : Nat) : Int := -↑(28*Duel.budget N:Nat)
def rightEdge (N : Nat) : Int := radius-(seed program).tap (3*deadline N+2)+1
def span (N : Nat) := (rightEdge N-leftEdge N).toNat

def emission (w : Bits) := (message (flags w) (depth w) (launch 0 w)).packet

def transmitter : Encoding where
  left := ⟨List.ofFn (fun i : Fin 28 => Cable.cold (-↑i.val-1)),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := leftEdge w.length
  data w := List.ofFn fun i : Fin (span w.length) => emission w (leftEdge w.length+↑i.val)

theorem packetSize (w : Bits) :
    transmitter.start w=leftEdge w.length ∧ (transmitter.data w).length=span w.length :=
  ⟨rfl,List.length_ofFn⟩

variable (xs : Bits) (n : Nat) (b : Bool)

theorem emitted : emission (raw xs n b)=(sender xs n b).packet := by
  rw [emission,scale,recover];rfl

theorem remoteWest (i : Int) (h : i<leftEdge (size xs.length n)) :
    (sender xs n b).packet i=Cable.cold i := by
  have g := bound xs n
  apply (sender xs n b).west
  change i≤ -↑(28*time xs n:Nat)
  unfold leftEdge at h
  omega

theorem remoteEast (i : Int) (h : rightEdge (size xs.length n)≤i) :
    (sender xs n b).packet i=false := by
  apply messageEast
  change radius-((basis xs.length n).tap (address xs.length n+1)-(1-2*↑(time xs n)))≤i
  have a : address xs.length n+1<3*deadline (size xs.length n)+2 := by
    have := bySize xs n
    unfold address
    omega
  have l := (seed program).decreasing a
  rw [basis,Focus.location]
  unfold rightEdge at h
  omega

private theorem unwrap (w : Bits) (x : Row)
    (e : emission w=x)
    (l : ∀i<leftEdge w.length,x i=Cable.cold i)
    (r : ∀i≥rightEdge w.length,x i=false) :
    transmitter.row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [transmitter]
  rw [e]
  split
  · rename_i h
    rw [l i h]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Carrier.periodic
    unfold leftEdge at h ⊢
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show leftEdge w.length+↑(i-leftEdge w.length).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  unfold span at h
  rw [r _ (by omega)]
  simp [Period.read]

theorem packet : transmitter.row (raw xs n b)=(sender xs n b).packet := by
  refine unwrap _ _ (emitted xs n b) ?_ ?_
  · rw [length];exact remoteWest xs n b
  rw [length];exact remoteEast xs n b

theorem standAlone (t : Nat) (e : time xs n≤t) :
    (run (transmitter.row (raw xs n b)) t (Cable.port t) ^^ Carrier.ray Cable.cold t 1)=b := by
  rw [packet,carried _ _ _ t e]

theorem install :
    let w := raw xs n b
    code.row w=Cable.join (station w.length) (transmitter.row w) := by
  dsimp only
  rw [encoded,packet,length]
  rfl

theorem attach (k : Nat) (h : height (size xs.length n)≤k) (t : Nat) :
    let w := raw xs n b
    detector.fires (run (Cable.join (Sluice.station k) (transmitter.row w)) t) ↔
      t=Sluice.report k ∧ Reaches (CTS.initial program w) := by
  dsimp only
  rw [packet,portable _ _ _ _ h,source]

end Rule30.SparseTag.Tide.Fixed
