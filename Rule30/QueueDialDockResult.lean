import Rule30.QueueDialDockClock
import Rule30.QueueDialDockVeto

/-! Two simultaneous detectors. The raw stationary column at zero
and the intrinsically timed moving detector have the same eventual
answer on the same loaded cyclic tag orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Ruler (frame)
open Tower.Sentry.Canal
open Compass.Pulse (Word)

def extent (v : Bits) := (shift v+75).toNat
def patch (v : Bits) :=
  List.ofFn fun i:Fin (extent v) => initial v (1+↑i.val)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := patch (Tri.extract w)

variable (v : Bits)

private theorem emptyOf {x : Row} {a : Int} {n : Nat}
    (w : Fast.Top x a 0x6be) (g : a+10≤↑n) (i : Int) (h : ↑n<i) : x i=false := by
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=a+↑k := ⟨(i-a).toNat,by omega⟩
  rw [w]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x6be<2^11)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem empty : ∀i>↑(extent v), initial v i=false :=
  emptyOf (header v) (by unfold extent;omega)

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

theorem placed : encoding.row (Tri.tape v)=initial v := by
  apply patchRow encoding (Tri.tape v) (initial v) (extent v) rfl rfl rfl _ (empty v) (west v)
  change patch (Tri.extract (Tri.tape v))=patch v
  rw [Tri.recovered]

theorem physical :
    let x := encoding.row (Tri.tape v)
    let s := Tri.start v
    let c := clock v
    x=c.x ∧ Binary.Loaded c Tri.machine ∧
    (∀t,Dual.strobe (view v (frame x t))=true ↔
      t%Common.cycle=c.P*Binary.elapsed Tri.machine (Tri.tape v) (Branch.command v)) ∧
    ((∃t,Dual.alarm (view v (frame x t))=true) ↔ Halts CTS.next CTS.halted s) ∧
    (Crossing.read x ↔ Halts CTS.next CTS.halted s) := by
  dsimp only
  rw [placed]
  have p := (selected v).2.2.2
  rw [(fixed v).1] at p
  refine ⟨(fixed v).1.symm,loaded v,p,?_,(reports v).trans (Tri.verdict v).symm⟩
  have u (t : Nat) := (same v t).2
  simp only [u]
  exact Dual.reports v

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
