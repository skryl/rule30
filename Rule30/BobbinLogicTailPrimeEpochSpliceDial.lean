import Rule30.BobbinLogicTailPrimeEpochTurnDial
import Rule30.BobbinLogicTailPrimeEpochSpliceBoard

/-!
At a common finite precision, the count survives the two instructions
following release. The first four raw cells distinguish the parity
needed to invert those instructions. The rest inherits the exact
prefix classification of the physical 48-tick orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (alt)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

variable {x y s t : Tape} {m n i j p : Nat} {b : Bool}

def initial := (14:Nat).testBit

theorem starts : Same 4 initial (Resume.code false 4) := tag false false

theorem repeatLow (b : Bool) (i : Nat) :
    quotient b false 4 i=quotient b false 4 (i%4) := by
  have z : ∀ (b : Bool) (r : Fin 4),
      move (alt b r.val) false (quotient b false 4 r.val)=
        quotient b false 4 ((r.val+1)%4) := by decide +kernel
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [quotient,ih,show alt b i=alt b (i%4) by unfold alt;rw [show i%4%2=i%2 by omega],
      show (i+1)%4=(i%4+1)%4 by omega]
    exact z b ⟨i%4,by omega⟩

def label (b : Bool) (i : Nat) :=
  let t := alt b i
  let u := quotient b false 4 i
  let d := !selected t u
  value (update t d (operand t false u)) d

theorem labelAt (b : Bool) (i : Nat) :
    decode (result b initial i)=label b (i%4) := by
  have z := decodeCode (applyTag (alt b i) (transfer (alt b i) (acts b starts i)))
  rw [result,z,repeatLow,show alt b i=alt b (i%4) by unfold alt;rw [show i%4%2=i%2 by omega]]
  rfl

theorem separates (l : 4≤m) (h : Same m (result b initial i) (result b initial j)) :
    i%4=j%4 := by
  have z : ∀ (b : Bool) (u v : Fin 4), label b u.val=label b v.val → u.val=v.val := by
    decide +kernel
  have e := decode_same (fun r hr => h r (by omega))
  rw [labelAt,labelAt] at e
  exact z b ⟨i%4,by omega⟩ ⟨j%4,by omega⟩ e

theorem paired (l : i%2=j%2) :
    Same m (result b initial i) (result b initial j) ↔
      Same m (current b 14 (i/2)) (current b 14 (j/2)) := by
  rw [result,result,show alt b i=alt b j by unfold alt;rw [l],
    run,run,Resume.sameFill,load,load,Resume.sameFill,←atBeat,←atBeat,
    show 24*i=48*(i/2)+24*(i%2) by omega,
    show 24*j=48*(j/2)+24*(j%2) by omega,l]
  exact during b 14 _ _ _

private theorem residue (hp : 0<p) (i : Nat) :
    i%(2*p)=2*((i/2)%p)+i%2 := by
  have h := reduction hp (i/2) (decide (i%2=1))
  rw [show (decide (i%2=1)).toNat=i%2 by
    by_cases e : i%2=1
    · simp [e]
    simp [show i%2=0 by omega],show 2*(i/2)+i%2=i by omega] at h
  exact h

theorem classification (l : 4≤m) (hp : 0<p) (g : Exact b 14 m p) (i j : Nat) :
    Same m (result b initial i) (result b initial j) ↔ i%(2*p)=j%(2*p) := by
  rw [residue hp,residue hp]
  constructor
  · intro h
    have e := separates l h
    have z := (g _ _).mp ((paired (by omega : i%2=j%2)).mp h)
    omega
  intro h
  exact (paired (by omega : i%2=j%2)).mpr ((g _ _).mpr (by omega))

theorem capacity (b : Bool) (k : Nat) :
    ∃m≤4+96*2^(k+1), 5≤m ∧ ∀i j,
      Same m (result b initial i) (result b initial j) ↔ i%2^(k+3)=j%2^(k+3) := by
  have e : Edge (14:Nat).testBit 3 := by
    refine ⟨rfl,?_⟩
    intro j l
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 14<2^4)
      (Nat.pow_le_pow_right (by decide) (by omega : 4≤j)))
  obtain ⟨n,l,_,g⟩ := dial b e (k+1)
  have a : 5≤n+1 := by
    by_cases a : 5≤n+1
    · exact a
    have f : ∀ (b : Bool) (j : Fin 4), current b 14 2 j.val=current b 14 0 j.val := by
      decide +kernel
    have u := (g 2 0).mp (fun j hj => f b ⟨j,by omega⟩)
    have y := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+1+1)
    rw [Nat.mod_eq_of_lt (by omega : 2<2^(k+1+1)),Nat.zero_mod] at u
    contradiction
  refine ⟨n+1,by omega,a,?_⟩
  intro i j
  rw [show 2^(k+3)=2*2^(k+1+1) by rw [Nat.pow_succ 2 (k+2),Nat.mul_comm]]
  exact classification (by omega) (Nat.pow_pos (by decide)) g i j

private theorem equivalent (h : Same m x s) (p : Same m y t) :
    Same m x y ↔ Same m s t :=
  ⟨fun e => h.symm.trans (e.trans p),fun e => h.trans (e.trans p.symm)⟩

/-- The assignments may release at different dates. Both continue on
their own blank-tail row, without replacing the register at release. -/
theorem precision (b : Bool) (k : Nat) :
    ∃m≤4+96*2^(k+1), 5≤m ∧ ∀ (w : List Nat) (a a' : Tape),
      Same m (registerView w a b initial m 48) (registerView w a' b initial m 48) ↔
        Weighted.total w a%2^(k+3)=Weighted.total w a'%2^(k+3) := by
  obtain ⟨m,l,h,e⟩ := capacity b k
  exact ⟨m,l,h,fun w a a' => (equivalent (trajectory w a b initial m)
    (trajectory w a' b initial m)).trans (e _ _)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
