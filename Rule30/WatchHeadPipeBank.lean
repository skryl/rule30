import Rule30.WatchHeadPipeVisit

/-!
With a completely free target at any chosen level, the two fresh
operands govern the time of the next read. Every 2048-tick opportunity
is accounted for. A single seed also works at every scale at once.
-/
namespace Rule30.HeadPipe
open Ruler (frame same)
open HeadContact (probe write Reaches Stops reaches_iff Train)

def Armed (y z : Bool) (i : Nat) (x : Row) := (train y z).Armed (level y z i) x

variable {x : Row} {y z : Bool} {i : Nat}

theorem farther {i k : Nat} (p : i<k) (y z : Bool) : slot y z i<slot y z k :=
  (train y z).increasing (by unfold level;omega)

theorem lower (y z : Bool) (i : Nat) : i+2≤slot y z i := by
  induction i with
  | zero => rw [entry];decide
  | succ i ih => have := farther (show i<i+1 by omega) y z;omega

theorem armed_iff :
    Armed y z i x ↔ ∀ j> -↑(slot y z i), x j=seed y z j := by
  rw [Armed,Train.Armed,Train.ray,←slot,show (train y z).site=0 by rfl,Int.zero_sub]
  rfl

theorem Armed.machine (h : Armed y z i x) : Machine y z x ∧ x (-1)=false := by
  apply prepared_iff.mp
  change Armed y z 0 x
  intro j hj
  have a : -↑(slot y z 0)<j := by
    rw [Train.ray,←slot,show (train y z).site=0 by rfl,Int.zero_sub] at hj
    exact hj
  rw [entry] at a
  exact armed_iff.mp h _ (by have := lower y z i;omega)

theorem Armed.schedule (h : Armed y z i x) (m : Nat) :
    Reaches (frame x (2048*m)) 0 (slot y z i) ↔ 2^level y z i ∣ m := by
  have k := (train y z).scheduled m (level y z i)
  have u := (train y z).pulse m
  change frame (seed y z) (2048*m) 0=true at u
  change Reaches (frame (seed y z) (2048*m)) 0 (slot y z i) ↔ _ at k
  have eq (j : Int) (l : 0-↑(slot y z i)<j) :
      frame x (2048*m) j=frame (seed y z) (2048*m) j :=
    same (a:= -↑(slot y z i)+1) (fun r p => armed_iff.mp h r (by omega)) _ j (by omega)
  have pulse := (eq 0 (by have := lower y z i;omega)).trans u
  rw [←k,reaches_iff pulse,reaches_iff u]
  exact ⟨fun t j l r => (eq j l).symm.trans (t j l r),
    fun t j l r => (eq j l).trans (t j l r)⟩

theorem Armed.cycle (h : Armed y z i x) :
    let d := slot y z i
    let w := frame x (period y z i)
    Armed y z i w ∧ w (-↑d)=(!x (-↑d)) ∧
    probe w 0 d=write x 0 d ∧ write x 0 d=(!probe x 0 d) := by
  have v := Train.Armed.toggle h
  rw [Train.ray,show (train y z).site=0 by rfl,Int.zero_sub] at v
  have k := Train.Armed.cycle h
  exact ⟨k.1,v,k.2⟩

/-- This period depends on the gate computed by two fresh operands. -/
theorem Armed.program (h : Armed y z i x) :
    let f := frame x 512
    let g := frame f 512
    let q := frame x 2048 (-1)
    let d := slot y z i
    let t := if q then 4096*2^i else 2048*2^i
    let w := frame x t
    f 3=(!y) ∧ f 1=z ∧
    g 1=(f 1 ^^ f 3) ∧ g 0=(f 0 ^^ !f 3) ∧
    q=((!f 3) || f 1) ∧
    (Stops (frame x 2048) 0 1 ↔ q=true) ∧
    Reaches w 0 d ∧ (∀ m, 0<m → 2048*m<t → ¬Reaches (frame x (2048*m)) 0 d) ∧
    Armed y z i w ∧ probe w 0 d=write x 0 d ∧ write x 0 d=(!probe x 0 d) := by
  obtain ⟨r,p⟩ := h.machine
  obtain ⟨u,b,c,d⟩ := r.run
  obtain ⟨a,k,_,_⟩ := r.branch p
  have val : frame x 2048 (-1)=((!frame x 512 3) || frame x 512 1) := by
    rw [c,r.supply.2.2.2.2.2,p,Bool.false_xor]
  refine ⟨r.supply.2.1,r.supply.2.2.2.1,u,b,val,k,?_⟩
  have time : (if frame x 2048 (-1) then 4096*2^i else 2048*2^i)=period y z i := by
    rw [a,period,level,Nat.pow_add,←Nat.mul_assoc]
    cases (y || z) <;> rfl
  rw [time]
  refine ⟨(h.schedule (2^level y z i)).2 (Nat.dvd_refl _),?_,h.cycle.1,h.cycle.2.2⟩
  intro m pos earlier reaches
  have := Nat.le_of_dvd pos ((h.schedule m).1 reaches)
  unfold period at earlier
  omega

theorem Armed.always (h : Armed y z i x) (m : Nat) :
    Armed y z i (frame x (period y z i*m)) :=
  Train.Armed.always h m

theorem bank (y z : Bool) (i m : Nat) :
    Armed y z i (frame (seed y z) (period y z i*m)) :=
  Armed.always (armed_iff.mpr (fun _ _ => rfl)) m

/-- The same physical T bit is the entry location under either
branch. It can hold either initial value, independently of Y and Z. -/
theorem Machine.entry (h : Machine y z x) (p : x (-1)=false) :
    let f := frame x 512
    let q := frame x 2048 (-1)
    let t : Nat := if q then 4096 else 2048
    q=((!f 3) || f 1) ∧
    (Reaches (frame x 2048) 0 2 ↔ q=false) ∧
    probe (frame x t) 0 2=write x 0 2 ∧ write x 0 2=(!x (-2)) ∧
    frame x 4096 (-2)=(x (-2) ^^ q) := by
  have b : Armed y z 0 x := prepared_iff.mpr ⟨h,p⟩
  have a := b.program
  have c := Train.Armed.read b
  rw [Train.ray,show (train y z).site=0 by rfl,Int.zero_sub,←slot,HeadPipe.entry] at c
  dsimp only at a ⊢
  rw [HeadPipe.entry,Nat.pow_zero,Nat.mul_one,Nat.mul_one] at a
  obtain ⟨_,_,_,_,v,_,_,_,_,u,w⟩ := a
  refine ⟨v,(h.branch p).2.2.1,u,?_,?_⟩
  · exact w.trans (congrArg Bool.not c)
  rw [(h.branch p).1,h.twice.2.2]

end Rule30.HeadPipe
