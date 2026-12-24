import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFan

/-! Site 400 is the sending rank for a sequence of targets
with unbounded positions. The target search uses only the
fixed reference program with Q=R=S=0. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray)
open Rail (Pair)
open Clock (Returns Tap)
set_option maxRecDepth 2400
set_option maxHeartbeats 700000

def scan (p : Nat) := Clock.seek (fun t k => Carrier.sample base t k) p 0 (Clock.bound p)

def width (n : Nat) := 16*2^n

def site (n : Nat) := scan (width n)

def ready (n : Nat) := max (399*8) ((site n-1)*width n)

theorem initial : Clock.Root base := by
  have g := root false false
  change Clock.Root (ray base 0) at g
  rwa [show ray base 0=base by funext j;simp [ray,Rule30.run]] at g

theorem found {p : Nat} (l : 0<p) : Tap base p (scan p) :=
  Clock.locate initial l (fun t k => Carrier.sample_eq base t k) 0 _
    (Nat.zero_add _) (initial.initial _)

private theorem at400 {k : Nat} (a : Tap base 8 k) : k=400 := by
  have f : word (program false false false) (522+8) 400=
      word (program false false false) 522 400 := by decide +kernel
  apply a.found (by decide) (s:=522) (returns f)
  rw [base,device,atRay,atRay]
  decide +kernel

theorem sender : Tap base 8 400 := by
  have a := found (by decide : 0<8)
  rw [at400 a] at a
  exact a

theorem positive (n : Nat) : 0<width n := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem target (n : Nat) : Tap base (width n) (site n) := found (positive n)

theorem growing (n : Nat) : site n<site (n+1) := by
  apply (target n).before (target (n+1))
  rw [width,width,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
  exact Nat.dvd_refl _

theorem bound (n : Nat) : n+401≤site n := by
  induction n with
  | zero => exact sender.before (target 0) (by decide)
  | succ n ih =>
    have z := growing n
    omega

theorem pair (n : Nat) : Pair base (ready n) 400 (site n) (4+4) (width n) := by
  have h := bound n
  refine ⟨by omega,by decide,positive n,⟨2^n,rfl⟩,?_,?_⟩
  · intro u l
    have g : (400-1)*8≤u := Nat.le_trans (Nat.le_max_left _ _) l
    exact ⟨sender.guard g,sender.prior.later g,sender.flip _ g⟩
  intro u l
  have g : (site n-1)*width n≤u := Nat.le_trans (Nat.le_max_right _ _) l
  exact ⟨(target n).guard g,(target n).prior.later g,(target n).flip _ g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
