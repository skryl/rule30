import Rule30.QueueDialVoteSignal

/-! The encoder picks out three literal inputs from the original
tape. The entire width, inverse horizon and plate location are
common to all eight choices at a given length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
open Tower.Sentry.Canal
open Compass.Pulse (Word)

def extract : Word → Bits
  | c::_::a::_::_::b::_::_::_ => ⟨a,b,c⟩
  | _ => ⟨false,false,false⟩

def decode (w : Word) :=
  let m := w.length/9
  (m,extract (w.drop (9*m)))

def extent (m : Nat) := (address m+3).toNat
def patch (m : Nat) (v : Bits) :=
  List.ofFn fun i:Fin (extent m) => initial m v (1+↑i.val)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := patch (decode w).1 (decode w).2

variable (m : Nat) (v : Bits) (l : 127≤m)

theorem leadSize (k : Nat) : (lead k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lead,List.length_cons,ih];omega

theorem recovered : decode (tape m v)=(m,v) := by
  have a : (tape m v).length/9=m := by
    rw [tape,List.length_append,leadSize,show (tail v).length=8 by rfl]
    omega
  have b : 9*m=(lead (3*m)).length := by rw [leadSize];omega
  rw [decode]
  simp only [a]
  rw [tape,b,List.drop_left]
  rfl

include l
private theorem finite (i : Int) (h : ↑(extent m)<i) : initial m v i=false := by
  unfold extent at h
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=address m+↑k := ⟨(i-address m).toNat,by omega⟩
  rw [header m v l]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 5<2^3)
    (Nat.pow_le_pow_right (by decide) (by omega)))

omit l in
private theorem patchRow (e : Encoding) (w : Word) (x : Row) (n : Nat)
    (a : e.start w=1) (b : e.left=wall) (c : e.right=⟨[false],by decide⟩)
    (r : e.data w=List.ofFn fun i:Fin n => x (1+↑i.val))
    (f : ∀i>↑n,x i=false) (g : Lower x 0 0) : e.row w=x := by
  funext i
  rw [Encoding.row]
  simp only [a,b,c,r]
  split
  · rw [wall_read]
    have q := g (1-i-1).toNat
    rw [show (0:Int)-↑(1-i-1).toNat=i by omega] at q
    exact q.symm
  split
  · simp only [r,List.get_eq_getElem,List.getElem_ofFn,show 1+↑(i-1).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  rw [f _ (by omega)]
  simp [Period.read]

theorem placed : encoding.row (tape m v)=initial m v := by
  apply patchRow encoding (tape m v) (initial m v) (extent m) rfl rfl rfl _ (finite m v l) (west m v l)
  unfold encoding
  dsimp only
  generalize h : decode (tape m v)=z
  have q : z=(m,v) := h.symm.trans (recovered m v)
  cases q
  rfl

theorem physical :
    encoding.row (tape m v)=(clock m v l).x ∧ Binary.Loaded (clock m v l) machine ∧
    (Crossing.read (encoding.row (tape m v)) ↔ Halts CTS.next CTS.halted (start (tape m v))) := by
  rw [placed m v l]
  exact ⟨(raw m v l).1.symm,loaded m v l,(reports m v l).trans (verdict m v).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
