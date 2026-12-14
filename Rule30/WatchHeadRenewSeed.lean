import Rule30.WatchHeadRenewDecode

/-!
The upper end holds a controller with both parity bits. The entire
lower receiver is prepared before starting. At tick 8 the controller
has changed one amount. At tick 9 it sends NOR into the gap.
-/
namespace Rule30.HeadRenew

open HeadBalances (Counts)
open HeadSplit (odd)
open HeadCascade (Meter block left right flight duration wind)
open Preload (Before rewind)

structure Input where
  u : Nat
  d : Nat
  ordered : d≤u
  q : Bool
  k : Bool

namespace Input
variable (c : Input)

def counts (p : Bool) : Counts := ⟨128*c.u+1,128*c.d+2,p,false,false,false⟩
def source := right 0 c.u
def marker := left 0 c.d
def bottom := c.marker-17-9
def width := (c.source-c.marker+17).toNat
def time := flight true c.d

theorem positions (p : Bool) :
    lower (c.counts p)=c.marker-32 ∧ upper (c.counts p)=c.source ∧
    base (c.counts p)=c.source-9 := by
  simp [lower,base,upper,counts,Counts.left,Counts.right,HeadBalances.measure,
    marker,source,right,left,flight,HeadCascade.base]
  omega

theorem parity (p : Bool) :
    odd (c.counts p).a=true ∧ odd (c.counts p).b=false ∧
    odd (c.counts p).next.a=p ∧ odd (c.counts p).next.b=p := by
  cases p <;> simp [counts,Counts.next,odd] <;> omega

theorem space : c.marker≤ -22 ∧ 22≤c.source ∧
    c.bottom+↑c.width=c.source-9 := by
  have a := duration true c.d
  have b := duration true c.u
  unfold bottom width source marker left right
  omega

def target (i : Nat) :=
  (block true c.k).testBit (c.source-1-i-(c.marker-17)).toNat

def seed : Row := fun i =>
  if i<c.bottom then decide (i=c.marker-32)
  else if i<c.source-9 then
    rewind (word true false c.q) 9 c.target (c.source-9-1-i).toNat
  else (word true false c.q).testBit (i-(c.source-9)).toNat

theorem initial : Holds c.seed (c.counts c.q) := by
  have p := c.space
  constructor
  · rw [(c.positions _).1]
    constructor
    · rw [seed,if_pos (by unfold bottom;omega),decide_eq_true rfl]
    intro i hi
    rw [seed,if_pos (by unfold bottom;omega),decide_eq_false (by omega)]
  rw [(c.positions _).2.2,(c.parity _).1,(c.parity _).2.1]
  intro i
  rw [seed,if_neg (by omega),if_neg (by omega),
    show (c.source-9+↑i-(c.source-9)).toNat=i by omega]
  rfl

theorem port : Port c.seed (c.source-9) true false c.q := by
  have u := c.initial.port
  rw [(c.positions _).2.2,(c.parity _).1,(c.parity _).2.1] at u
  exact u

theorem stored : Port (run c.seed 8) (c.source-1) c.q c.q (!c.q) := by
  have a := c.port.advance
  simpa [show c.source-9+8=c.source-1 by omega] using a

private theorem loaded : Before c.seed (c.source-9) c.width
    (rewind (word true false c.q) 9 c.target) := by
  intro i hi
  have a := c.space
  rw [seed,if_neg (by omega),if_pos (by omega),
    show (c.source-9-1-(c.source-9-1-↑i)).toNat=i by omega]

theorem armed : Meter (run c.seed 9) 0 c.u c.d c.k := by
  have high : Packet.Has c.seed (c.source-9) (2*9) (word true false c.q) :=
    fun i _ => c.port i
  have z := wind c.loaded high
  rw [show c.source-9+↑(9:Nat)=c.source by omega] at z
  have a := c.space
  have ready (i : Int) (lo : c.marker-17≤i) (hi : i<c.source) :
      run c.seed 9 i=(block true c.k).testBit (i-(c.marker-17)).toNat := by
    have h := z (c.source-1-i).toNat (by unfold bottom at a;omega)
    rw [target,show c.source-1-↑(c.source-1-i).toNat=i by omega] at h
    exact h
  refine ⟨c.ordered,?_,?_⟩
  · intro i hi
    change _=run c.seed 9 (c.marker-17+↑i)
    rw [ready _ (by omega) (by omega),
      show (c.marker-17+↑i-(c.marker-17)).toNat=i by omega]
  intro i lo hi
  change c.marker<i at lo
  rw [ready _ (by omega) hi,HeadCascade.short _ _ (by omega)]

end Input
end Rule30.HeadRenew
