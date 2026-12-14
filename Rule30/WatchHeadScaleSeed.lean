import Rule30.WatchHeadScaleInput

/-!
Preload the lower receiver through two complete 736-tick commands.
The receiver uses two independent lengths and a freely chosen bit.
The compiler takes no equality flag.
-/
namespace Rule30.HeadScale.Input
open Plan.Packed (pack pack_bit)
open HeadRates (tick shift tape)
open HeadCascade (block)
open Quad.Hidden (bank blank)
open Preload (Before rewind pre)

variable (c : Input)

def top : Row := fun j => HeadRates.seed c.state c.p (j-↑(start c.u))

def packed := pack (fun i => c.top (c.base+i)) (2*1472)

def target (i : Nat) := (block true c.k).testBit (c.source-1-i-(c.marker-17)).toNat

def before : Preload.Bits
  | 0 => true
  | i+1 => pre 1 c.target i

def seed : Row := fun j =>
  if j<c.floor then false
  else if j<c.base then rewind c.packed 1472 c.before (c.base-1-j).toNat
  else c.top j

theorem boundary (j : Int) (l : c.base≤j) : c.seed j=c.top j := by
  have a := c.geometry
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem initial : Panel c.seed c.state c.p 0 := by
  have a (i : Int) (hi : -26≤i) :
      shift c.seed (seat c.state 0) i=HeadRates.seed c.state c.p i := by
    rw [shift,c.ports.1,c.boundary _ (by omega),top,
      show i+(c.base+26)-↑(start c.u)=i by unfold base;omega]
  have h := (HeadRates.initial c.p c.state).2
  constructor
  · intro i hi
    rw [a _ (by omega)]
    exact h.group _ hi
  intro i hi
  rw [a _ (by omega),h.high i hi]

theorem running (n : Nat) : Panel (run c.seed (tick n)) c.state c.p n :=
  c.initial.forever _

theorem exteriors :
    (∀ j<c.floor, c.seed j=false) ∧
    (∀ j≥(372:Int)*↑(8*HeadRates.size c.state.a c.p:Nat),
      c.seed (j+↑(start c.u))=bank blank j) ∧
    ∀ j, bank blank (j+372)=bank blank j := by
  refine ⟨?_,?_,Quad.Hidden.periodic⟩
  · intro j hj;rw [seed,if_pos hj]
  intro j hj
  rw [c.boundary _ (by unfold base;omega),top,Int.add_sub_cancel]
  exact (HeadRates.exteriors c.p c.state).2.1 _ hj

private theorem loaded :
    Before c.seed c.base (c.width+1) (rewind c.packed 1472 c.before) := by
  intro i hi
  rw [seed,if_neg (by unfold floor;omega),if_pos (by omega),
    show (c.base-1-(c.base-1-↑i)).toNat=i by omega]

theorem waiting : Before (run c.seed 1472) c.source (c.width+1) c.before := by
  have h : Packet.Has c.seed c.base (2*1472) c.packed := by
    intro i hi
    rw [packed,pack_bit,decide_eq_true hi,Bool.true_and,c.boundary _ (by omega)]
  have g := HeadCascade.wind c.loaded h
  rwa [show c.base+↑(1472:Nat)=c.source by have := c.geometry;omega] at g

theorem guard : run c.seed 1472 (c.source-1)=true := by
  have h := c.waiting 0 (by omega)
  rw [Int.natCast_zero,Int.sub_zero] at h
  exact h

theorem prepared : Before (run c.seed 1472) (c.source-1) c.width (pre 1 c.target) := by
  intro i hi
  have h := c.waiting (i+1) (by omega)
  rw [show c.source-1-↑(i+1:Nat)=c.source-1-1-↑i by omega] at h
  exact h

end Rule30.HeadScale.Input
