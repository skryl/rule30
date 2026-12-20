import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteGateTrial

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The actual terminal contact is the carry. A low contact always
launches the same one-pulse state, even when assigned early in
a diagnostic. In contrast, high on a positive visit passes
the remaining delay to the next record.
-/

namespace Field.Write.Gate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d z : Bool}

def nextCount (i : Nat) (c b : Bool) :=
  if b then (if i==0 then 0 else i+(!c).toNat) else 1
def nextCarry (i : Nat) (c b : Bool) := b && ((i==0) || c)

theorem branch (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s) (b : Bool) :
    let y := steps (place x n b) 79
    Running y (n+152) (nextCount i c b) (nextCarry i c b) ∧
    drop y (n+152)=fillTrace (stack 8) s := by
  by_cases q : b=signal c (i==0)
  · have e : place x n b=steps x 17 := by
      funext j
      rw [place,RingScan.replace]
      split
      · subst j
        exact q.trans (read hn h p).symm
      rfl
    dsimp only
    rw [e,←steps_add]
    have a := advance hn h p
    subst b
    have u (i : Nat) (c : Bool) :
        nextCount i c (signal c (i==0))=i+(plus true c).toNat ∧
        nextCarry i c (signal c (i==0))=c := by
      cases i <;> cases c <;> simp [nextCarry,nextCount,signal,plus]
    rw [(u i c).1,(u i c).2]
    exact a
  have a := trial hn h p
  have u (i : Nat) (c b : Bool) (q : b≠signal c (i==0)) :
      b=(!signal c (i==0)) ∧ nextCount i c b=(signal c (i==0)).toNat ∧
      nextCarry i c b=(!signal c (i==0)) := by
    cases i <;> cases c <;> cases b <;> simp [signal,nextCount,nextCarry] at *
  obtain ⟨e,m,k⟩ := u i c b q
  rw [m,k,e]
  exact a

theorem visit (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s) (l : j≤i) :
    steps x (12*j+8) (n+17)=false ∧
    steps x (12*j+17) (n+17)=(c || !(i==j)) := by
  have a : Armed (steps x 8) n i c true s := ⟨x,rfl,h,p⟩
  have e := a.wait l
  rw [←steps_add,Nat.add_comm 8] at e
  refine ⟨e.read,?_⟩
  rw [show i=j+(i-j) by omega] at h
  have g : drop (steps x (12*j)) n=slot true (fillTrace (stack j) s) := by
    rw [Repeat.before,show trace _ _ _=stack j from h.pulses.split.1,p,shift]
  have r : (i-j==0)=(i==j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  rw [steps_add,read hn h.delay g,signal,r]

theorem terminal (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s)
    (a : Stable s) (b : Bool) :
    let y := steps (RingScan.replace (steps x (12*i+17)) (n+17) b) 79
    Running y (n+152) (!b).toNat b ∧ drop y (n+152)=s := by
  have v : Running x n (i+0) c := h
  have t := v.pulses.split.1.stock p (ready true a)
  have g := branch hn v.delay t b
  have e : nextCount 0 c b=(!b).toNat := by cases b <;> rfl
  have l : nextCarry 0 c b=b := by cases b <;> rfl
  rw [e,l,stack,cycle a] at g
  rw [steps_add]
  exact g

end Field.Write.Gate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
