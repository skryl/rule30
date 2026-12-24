import Rule30.BobbinLogicTailPrimeEpochSwitchPulsePeriod

/-!
Two adjacent logical loads have divergent actions at every higher
digit. Interpolate between these finite patches by changing one
initial site at a time. At least one fixed adjacent pair still has
divergent actions at arbitrarily large ranks. No choice of patch
depends on the desired depth in the final existence statement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
open Readout

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {R : Nat → Nat} {s a b : Tape} {d i cap : Nat}

def Wide (R : Nat → Nat) (i : Nat) (a b : Tape) :=
  ∀bound,∃m,bound<m ∧ ∃t,request a R i m t≠request b R i m t

theorem canonical (h : Tower s d R) (i : Nat) (p : Chain.Signs) (n : Nat) :
    Wide R i (load s R i p n) (load s R i p (n+1)) := by
  intro bound
  obtain ⟨k,_,_,e⟩ := reaches h i p n (bound+1) (by omega)
  obtain ⟨q,x,y,_⟩ := e 0
  refine ⟨bound+1,by omega,k+2^(bound+1)*0,?_⟩
  exact (show ∀a b c d : Bool,a=c → b=a → d≠c → (a ^^ b)≠(c ^^ d)
    by decide) _ _ _ _ q x y

def mix (a b : Tape) (k : Nat) : Tape := fun j => if j<k then b j else a j

theorem ends (a b : Tape) (h : ∀j,cap≤j → a j=b j) :
    mix a b 0=a ∧ mix a b cap=b := by
  constructor
  · funext j;simp [mix]
  funext j
  by_cases l : j<cap
  · simp [mix,l]
  simp [mix,l,h j (by omega)]

theorem beside (a b : Tape) (k : Nat) :
    ∀j,j≠k → mix a b k j=mix a b (k+1) j := by
  intro j e
  by_cases l : j<k
  · rw [mix,mix,if_pos l,if_pos (by omega)]
  rw [mix,mix,if_neg l,if_neg (by omega)]

/-- For a specified target this supplies a finite-search version:
    just evaluate all adjacent loads at the supplied visit. -/
theorem choose_site (a b : Tape) (R : Nat → Nat) (i m t : Nat)
    (h : ∀j,cap≤j → a j=b j) (e : request a R i m t≠request b R i m t) :
    ∃k<cap,request (mix a b k) R i m t≠request (mix a b (k+1)) R i m t := by
  apply Classical.byContradiction
  intro q
  have f (n : Nat) (l : n≤cap) :
      request (mix a b n) R i m t=request a R i m t := by
    induction n with
    | zero => rw [(ends a b h).1]
    | succ n ih =>
      have y : request (mix a b n) R i m t=request (mix a b (n+1)) R i m t :=
        Classical.byContradiction fun z => q ⟨n,l,z⟩
      exact y.symm.trans (ih (by omega))
  have w := f cap (by omega)
  rw [(ends a b h).2] at w
  exact e w.symm

private theorem split_wide (e : Wide R i a b) (middle : Tape) :
    Wide R i a middle ∨ Wide R i middle b := by
  by_cases p : Wide R i a middle
  · exact Or.inl p
  have c : ∃limit,∀m,limit<m → ∀t,request a R i m t=request middle R i m t := by
    apply Classical.byContradiction
    intro q
    apply p
    intro limit
    apply Classical.byContradiction
    intro h
    exact q ⟨limit,fun m l t => Classical.byContradiction fun z => h ⟨m,l,t,z⟩⟩
  obtain ⟨limit,h⟩ := c
  right
  intro bound
  obtain ⟨m,l,t,w⟩ := e (bound+limit)
  exact ⟨m,by omega,t,fun z => w ((h m (by omega) t).trans z)⟩

private theorem interpolate (R : Nat → Nat) (i cap : Nat) (f : Nat → Tape)
    (e : Wide R i (f 0) (f cap)) : ∃k<cap,Wide R i (f k) (f (k+1)) := by
  induction cap with
  | zero => obtain ⟨_,_,_,h⟩ := e 0;exact False.elim (h rfl)
  | succ n ih =>
    rcases split_wide e (f n) with a|b
    · obtain ⟨k,s,h⟩ := ih a
      exact ⟨k,by omega,h⟩
    exact ⟨n,by omega,b⟩

/-- The index in this theorem is chosen by a finite pigeonhole
    argument across unboundedly many targets. -/
theorem one_site (h : ∀j,cap≤j → a j=b j) (e : Wide R i a b) :
    ∃k<cap,Wide R i (mix a b k) (mix a b (k+1)) := by
  apply interpolate
  rw [(ends a b h).1,(ends a b h).2]
  exact e

structure Literal (a b : Tape) (k cap : Nat) : Prop where
  pin : a k≠b k
  only : ∀j,j≠k → a j=b j
  inside : k<cap
  tail : ∀j,cap≤j → a j=false ∧ b j=false
  left : read a=initial false
  right : read b=initial false

theorem sensitive (h : Tower s d R) (e : Edge s d) (i : Nat) (p : Chain.Signs) :
    ∃a b k cap,Literal a b k cap ∧ R (i+2)≤k ∧ Wide R i a b := by
  let u := load s R i p 0
  let v := load s R i p 1
  let cap := edgeBound d i (Readout.base s R i p+4*0)+edgeBound d i (Readout.base s R i p+4*1)+1
  have tail (j : Nat) (l : cap≤j) : u j=false ∧ v j=false :=
    ⟨(finite e R i p 0).2 j (by unfold cap at l;omega),
     (finite e R i p 1).2 j (by unfold cap at l;omega)⟩
  have same (j : Nat) (l : cap≤j) : u j=v j := (tail j l).1.trans (tail j l).2.symm
  obtain ⟨k,l,w⟩ := one_site same (canonical h i p 0)
  have o := beside u v k
  have diff : mix u v k k≠mix u v (k+1) k := by
    intro eq
    have g : mix u v k=mix u v (k+1) := by
      funext j
      by_cases z : j=k
      · rwa [z]
      exact o j z
    obtain ⟨_,_,_,t⟩ := w 0
    rw [g] at t
    exact t rfl
  have begin : Same (R (i+2)) u v := (first h i p 0).1
  have early : R (i+2)≤k := by
    apply Nat.le_of_not_gt
    intro q
    apply diff
    rw [mix,mix,if_neg (by omega),if_pos (by omega)]
    exact begin k q
  have steady (a : Nat) : read (mix u v a)=initial false := by
    have range : 7≤R (i+2) := h.low ▸ h.order (Nat.zero_le _)
    have m : Same 7 (mix u v a) u := by
      intro j b
      rw [mix]
      split
      · exact (begin j (by omega)).symm
      rfl
    rw [read_same m]
    exact h.reset _
  refine ⟨_,_,k,cap,⟨diff,o,l,?_,steady k,steady (k+1)⟩,early,w⟩
  intro j q
  rw [mix,mix,if_neg (by omega),if_neg (by omega)]
  exact ⟨(tail j q).1,(tail j q).1⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
