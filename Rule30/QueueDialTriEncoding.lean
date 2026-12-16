import Rule30.QueueDialTriSignal

/-! Read the literal input bits at offsets 1, 3 and 7. The patch
width and location are common to all eight choices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Tower.Sentry.Canal
open Compass.Pulse (Word)

def extract : Word → Bits
  | _::c::_::b::_::_::_::a::_ => ⟨a,b,c⟩
  | _ => ⟨false,false,false⟩

def extent := (d+81).toNat
def patch (v : Bits) :=
  List.ofFn fun i:Fin extent => initial v (1+↑i.val)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := patch (extract w)

variable (v : Bits)

theorem recovered : extract (tape v)=v := rfl

private theorem emptyOf {x : Row} {a : Int} {n : Nat}
    (w : Fast.Top x a 0x6be) (g : a+10≤↑n) (i : Int) (h : ↑n<i) : x i=false := by
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=a+↑k := ⟨(i-a).toNat,by omega⟩
  rw [w]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x6be<2^11)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem empty : ∀i>↑extent, initial v i=false :=
  emptyOf (header v) (by unfold address extent;omega)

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

theorem placed : encoding.row (tape v)=initial v := by
  apply patchRow encoding (tape v) (initial v) extent rfl rfl rfl _ (empty v) (west v)
  unfold encoding
  dsimp only
  generalize h : extract (tape v)=z
  have q : z=v := h.symm.trans (recovered v)
  cases q
  rfl

theorem physical :
    encoding.row (tape v)=(clock v).x ∧ Binary.Loaded (clock v) machine ∧
    (Crossing.read (encoding.row (tape v)) ↔ Halts CTS.next CTS.halted (start v)) := by
  rw [placed]
  exact ⟨(raw v).1.symm,loaded v,(reports v).trans (verdict v).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
