import Rule30.ForwardLoomToll

/-! Deliver an arbitrary bit at a common rendezvous. Its literal
is read at one cell. All higher cells can vary independently. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile Weave
open Ruler (frame)
open Fir (view)

structure Relay where
  out : Int
  w : Bits
  wait : Nat
  exactTime : wait=price w.length+64*w.count true

namespace Relay
variable (p : Relay)

def lower := p.out-↑p.wait
def head := p.lower+↑(cells p.w.length)
def tap := p.head+957
def phase := 17+offset (line p.w)

def panel (x y : Row) : Row := fun i =>
  if i<p.lower then Mirror.rewind (view y p.out) p.phase p.wait (p.lower-1-i).toNat
  else place x p.head (line p.w) i

def Ready (x y : Row) := ∀ i<p.tap,x i=p.panel x y i

theorem range : p.out≤p.head ∧ p.lower≤p.head := by
  have := p.exactTime
  have := length_bound p.w
  unfold head lower
  omega

theorem above (x y : Row) {i : Int} (l : p.tap≤i) : p.panel x y i=x i := by
  rw [panel,if_neg (by have := p.range;unfold tap at *;omega),upper _ _ _ l]

theorem below (x z y : Row) {i : Int} (l : i<p.tap) : p.panel x y i=p.panel z y i := by
  rw [panel,panel,separate x z _ _ l]

theorem ready (x y : Row) : p.Ready (p.panel x y) y := fun _ hi => p.below _ _ _ hi

theorem base : p.head-↑(width (line p.w))=p.lower := by rw [head,size];omega

theorem align : (p.phase+p.wait)%34=2 := by
  have k := alignment (line p.w) false
  rw [(times p.w false).1,(times p.w false).2,←p.exactTime,
    show Bool.toNat false=0 from rfl,Nat.mul_zero,Nat.add_zero] at k
  exact k

variable {p} {x y : Row}

theorem Ready.weave (g : p.Ready x y) : Loaded x p.head (line p.w) := by
  have z := Weave.loaded x p.head (line p.w)
  have e := p.base
  constructor
  · apply Scale.congruent z.1
    intro i hi l
    rw [g i (by unfold tap;omega),panel,if_neg (by omega)]
  intro i hi
  rw [g _ (by unfold tap;omega),panel,if_neg (by omega),z.2 _ hi]

theorem Ready.flip (g : p.Ready x y) : p.Ready (Mast.flip x p.tap) y := by
  intro i hi
  rw [Mast.flip,if_neg (by omega),g _ hi,p.below _ _ _ hi]

theorem Ready.idle (g : p.Ready x y) {t : Nat} (h : t<p.wait) :
    Strip (frame x t) p.lower 2 (pair (p.phase+t)) := by
  rw [←p.base]
  apply g.weave.idle rfl
  rw [(times ..).2,←p.exactTime]
  omega

theorem Ready.relay (g : p.Ready x y) : run x p.wait p.out=x p.tap := by
  have z := g.weave.first (s:=x p.tap) rfl
  rw [(times ..).2,←p.exactTime,p.base] at z
  have e : frame x p.wait p.lower=run x p.wait p.out := by
    rw [frame,lower,Int.sub_add_cancel]
  rw [←e]
  cases h : x p.tap
  · rw [h,show Bool.toNat false=0 from rfl,Nat.mul_zero,Nat.add_zero] at z
    exact z.2.1
  rw [h] at z
  rw [z.1 _ (by rw [show Bool.toNat true=1 from rfl];omega),pair,
    show (17+offset (line p.w)+p.wait)%34=2 from p.align]
  exact (live false).2

theorem Ready.trace (g : p.Ready x y) (t u : Nat) (e : t+u=p.wait) :
    ∀ i : Nat, frame x t (p.lower-↑i-1)=
      Mirror.rewind (view y p.out) (p.phase+t) u i := by
  induction t generalizing u with
  | zero =>
    rw [Ruler.origin,Nat.add_zero,show u=p.wait by omega]
    intro i
    rw [g _ (by have := p.range;unfold tap;omega),panel,if_pos (by omega)]
    congr 1
    omega
  | succ t ih =>
    have z := ih (u+1) (by omega)
    rw [←Nat.add_assoc]
    exact Scale.recover (g.idle (by omega)) (y:=Mirror.rewind (view y p.out) (p.phase+t+1) u) z

theorem Ready.restore (g : p.Ready x y) (i : Int) (l : i<p.out) :
    run x p.wait i=y i := by
  have z := g.trace p.wait 0 rfl (p.out-i-1).toNat
  rw [frame,show p.lower-↑(p.out-i-1).toNat-1+↑p.wait=i by unfold lower;omega,
    Mirror.rewind] at z
  dsimp only at z
  rw [view,show p.out+(-↑(p.out-i-1).toNat-1)=i by omega] at z
  exact z

end Relay
end Rule30.ForwardLoom.Toll
