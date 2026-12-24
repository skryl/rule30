import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanFunctions

/-! Route an actual computed truth word into the physical update
on any higher rank. The emitting cell is at a fixed location for
all data choices and all repetitions. Both address parities use
a direct flight with zero accumulated XOR mask. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray)
open Rail (Contact)
open Phase.Arc (Action Table distance)

def parity (n : Nat) := decide ((site n-402)%2=1)

def lag (n : Nat) := distance 400 (site n)

theorem geometry (n : Nat) : site n=track (parity n)+2*lag n+2 ∧ 95≤lag n := by
  have h := remote n
  unfold track lag distance parity
  by_cases a : (site n-402)%2=1
  · simp only [decide_eq_true a,Bool.toNat_true]
    omega
  simp only [decide_eq_false a,Bool.toNat_false]
  omega

theorem repeats (n t k j : Nat) (l : 752≤t) (m : j≤591) (r s : Bool) :
    Trio.bit (layout r s) j (t+width n*k)=Trio.bit (layout r s) j t := by
  rw [Trio.bit,Trio.bit,layout,Phase.Arc.atTime,Phase.Arc.atTime,
    show t+width n*k+Phase.Arc.delay 4 r s=t+Phase.Arc.delay 4 r s+16*(2^n*k) by
      rw [width,←Nat.mul_assoc];omega]
  exact ((segment.later (show 752≤t+Phase.Arc.delay 4 r s by omega)).times (2^n*k)) _ (by omega)

structure Gate (x : Row) (n u e : Nat) (q w : Bool) : Prop where
  xorAt : Trio.bit x 400 u=q
  routed : Contact x (track (parity n)+2*e) (site n) (u+e) (lag n-e)
    w (Trio.bit x (site n) (u+lag n)) false
  pulse : source x (u+lag n) (site n)=w
  changed : Trio.bit x (site n) (u+lag n+1)=(Trio.bit x (site n) (u+lag n) ^^ w)
  again : Trio.bit x (site n) (u+lag n+width n)=(!Trio.bit x (site n) (u+lag n))

variable {n u e : Nat} {x : Row} {q w : Bool}

theorem exactFlight (l : e<96) (a : Action x 400 (site n) u (lag n) (width n) q w)
    (c : Trio.bit x (track (parity n)+2*e) (u+e)=w) : Gate x n u e q w := by
  obtain ⟨z,p⟩ := geometry n
  have k : site n=track (parity n)+2*e+2*(lag n-e)+2 := by omega
  have g : u+e+(lag n-e)=u+lag n := by omega
  have h : ray x (u+e+(lag n-e)) (↑(site n)-1)=false := by rw [g];exact a.guard
  have y : source x (u+e+(lag n-e)) (site n)=(w ^^ false) := by
    rw [g,Bool.xor_false];exact a.pulse
  have b : Trio.bit x (site n) (u+e+(lag n-e))=Trio.bit x (site n) (u+lag n) := by rw [g]
  obtain ⟨m,d⟩ := Rail.transfer k c h b y
  refine ⟨a.sender,⟨⟨c,b,y⟩,h,m,?_,d⟩,a.pulse,a.write,a.next⟩
  rw [g,Bool.xor_false]
  exact a.write

def offsetAt (n u : Nat) (f g a : Bool) := find (parity n) u (Trio.test f g a)

theorem direct (l : 752≤u) {f g a m : Bool}
    (b : Table base 400 (site n) 4 (width n) (lag n) u f g a m) :
    let e := offsetAt n u f g a
    e<96 ∧ ∀r s : Bool,∀k : Nat,
      Gate (layout r s) n (u+width n*k) e (m ^^ (r ^^ s)) (Trio.test f g a r s) := by
  obtain ⟨v,y⟩ := functions (parity n) u l (Trio.test f g a)
  refine ⟨v,?_⟩
  intro r s k
  apply exactFlight v (b r s k)
  have z : track (parity n)≤401 := by unfold track;cases parity n <;> decide
  rw [Nat.add_right_comm,←layout,repeats n _ _ _ (by omega) (by omega)]
  exact y r s

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
