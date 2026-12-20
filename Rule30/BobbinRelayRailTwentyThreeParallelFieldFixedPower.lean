import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPort

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Under one full pulse any finite supply prefix undergoes a triangular
permutation. Repeating that pulse 2^m times restores the first m
bits of every supply, regardless of whether one pulse preserves it.
-/

namespace Field.Machine.Fixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s t : Tape} {n i j d w : Nat} {c : Bool} {f : Nat → Registers}

theorem delta (a : Trace) (e : ∀j<n,x j=y j) :
    (fillTrace a x n ^^ fillTrace a y n)=(x n ^^ y n) := by
  induction a with
  | nil => rfl
  | cons q a ih =>
    have b : ∀u v z : Bool, ((u ^^ z) ^^ (v ^^ z))=(u ^^ v) := by decide
    rw [fillTrace,fillTrace,←ih]
    match n with
    | 0 => rw [fill,fill,b]
    | 1 => rw [fill,fill,fillLocalMany e a 0 (by omega),b]
    | n+2 => rw [fill,fill,push,push,fillLocalMany e a n (by omega),
                  fillLocalMany e a (n+1) (by omega),b]

theorem doubling (a : Trace) (e : ∀j<n,fillTrace a x j=x j) :
    ∀j<n+1,fillTrace a (fillTrace a x) j=x j := by
  intro j hj
  by_cases l : j<n
  · exact (fillLocalMany e a j l).trans (e j l)
  have u : ∀p q r : Bool, (p ^^ q)=(q ^^ r) → p=r := by decide
  rw [show j=n by omega]
  exact u _ _ _ (delta a e)

theorem restores (w : Nat) (s : Tape) :
    ∀j<w,fillTrace (stack (2^w)) s j=s j := by
  induction w with
  | zero => omega
  | succ w ih =>
    have e : stack (2^(w+1))=stack (2^w)++stack (2^w) := by
      rw [Nat.pow_succ,Nat.mul_two,stack,stack,append_train]
    rw [e,fill_append]
    exact doubling _ ih

theorem tickSame (e : ∀j<n,x j=y j) (r : Nat) :
    ∀j<n,steps x r j=steps y r j := by
  induction r with
  | zero => exact e
  | succ r ih => exact Rec.pushSame ih

theorem localState (hn : 2≤n) (h : Running x n i c) (e : ∀j<n,x j=y j) :
    Running y n i c := by
  refine ⟨?_,⟨Race.Guard.agree hn h.mark.future (tickSame e _)⟩⟩
  have r := Race.Guard.agree hn h.pulses.future e
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at r
  exact r

theorem nearby (h : Port s t d w c f) (hn : 2≤n) (a : Running x n i c)
    (e : ∀j<w+3,drop x n j=s j) :
    Running (steps x d) (n+w) (f i).pulses (f i).data ∧
    Same (drop (steps x d) (n+w)) t := by
  let y := Rec.concat x n s
  have r : ∀j<n,x j=y j := fun j hj => (if_pos hj).symm
  obtain ⟨u,b⟩ := h hn (localState hn a r) (Rec.tail x s n)
  have l : ∀j<n+w+3,y j=x j := by
    intro j hj
    by_cases m : j<n
    · exact (r j m).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
    change drop y n j=drop x n j
    rw [show drop y n=s from Rec.tail _ _ _,e _ (by omega)]
  have v := tickSame l d
  refine ⟨localState (by omega) u (fun j hj => v j (by omega)),?_⟩
  intro j hj
  exact (v (n+w+j) (by omega)).symm.trans (b j hj)

end Field.Machine.Fixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
