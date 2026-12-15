import Rule30.WatchHeadLiftInstall

/-!
Neither a finite number of changing rays nor a bounded set of
temporal periods suffices on the enabled branch. Every fixed ray
still has a finite return time.
-/
namespace Rule30.HeadLift
open Ruler
open HeadFuse (Pair)

def Repeats (x : Row) (j : Int) (p : Nat) :=
  0<p ∧ ∀ t : Nat,frame x (p+t) j=frame x t j

theorem double {x : Row} {j : Int} {p : Nat} (h : ∀ k≥j,frame x p k=x k) :
    ∀ k≥j-1,frame x (p+p) k=x k := by
  intro k a
  rw [add]
  by_cases g : j≤k
  · exact (same h _ _ g).trans (h _ g)
  by_cases e : frame x p k=x k
  · have q : ∀ r≥k,frame x p r=x r := by
      intro r l
      by_cases d : r=k
      · rw [d];exact e
      exact h _ (by omega)
    exact (same q _ _ (Int.le_refl _)).trans e
  have f : Rightmost (frame x p) x k := ⟨e,fun r l => h r (by omega)⟩
  have u := (front f p).1
  exact Bool.eq_not_of_ne u |>.trans (by rw [Bool.eq_not_of_ne e,Bool.not_not])

theorem bounded (b : Pair) (m : Nat) :
    ∀ j : Int,j≥(-14:Int)-(m:Int) → frame (input b) (15*2^m) j=input b j := by
  induction m with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,Int.natCast_zero,Int.sub_zero]
    intro j v
    rw [sourceUpper _ _ _ (by unfold cut;omega),input,if_neg (by unfold cut;omega)]
    exact HeadFuse.above (HeadFuse.load (HeadFuse.tape [b])) 0
      (fun i l => HeadFuse.lower _ _ l) j (by unfold HeadFuse.ray;omega)
  | succ m ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,
      show (-14:Int)-↑(m+1:Nat)= -14-↑m-1 by omega]
    exact double ih

theorem returns (b : Pair) (j : Int) : ∃ p,Repeats (input b) j p := by
  let m := (-14-j).toNat
  have h : -14-↑m≤j := by unfold m;omega
  refine ⟨15*2^m,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),?_⟩
  intro t
  rw [add]
  exact same (bounded b m) t _ h

theorem Repeats.many {x : Row} {j : Int} {p : Nat} (h : Repeats x j p) (k t : Nat) :
    frame x (k*p+t) j=frame x t j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm (k*p) p,Nat.add_assoc,h.2,ih]

variable {b : Pair} {n t : Nat} {z : Bool}

theorem Tap.cost (e : Tap b n t z) (p : Nat)
    (h : Repeats (input b) (address n z) p) : t+1<15*p := by
  apply Classical.byContradiction
  intro m
  let u := t+1-15*p
  have l : u≤t := by unfold u;have := h.1;omega
  have q : Quiet (input b) (cut (n+1)) (state (n+1)) u :=
    fun k g => e.1.1 k (by omega)
  have a := h.many 15 u
  rw [show 15*p+u=t+1 by unfold u;omega,e.pair.1,before _ _ _ q] at a
  have sameValue : value (state (n+1)+u+14) z=value (state (n+1)+t) z := by
    unfold value belt
    rw [show (state (n+1)+u+14)%15=(state (n+1)+t)%15 by unfold u;omega]
  rw [sameValue] at a
  exact (Bool.not_eq_self _).mp a

theorem growing (h : b.high=true) (m : Nat) :
    ∃ j,j< -(m:Int) ∧ (∃ p,Repeats (input b) j p) ∧
      ∀ p,Repeats (input b) j p → m<p := by
  obtain ⟨r,z,_,l,_,e,_⟩ := forever h m
  refine ⟨address (m+2) z,?_,returns b _,?_⟩
  · unfold address cut
    split <;> omega
  intro p g
  have c := e.cost p g
  omega

theorem globalPeriod (b : Pair) :
    (∃ p,0<p ∧ frame (input b) p=input b) ↔ b.high=false := by
  constructor
  · rintro ⟨p,h,e⟩
    cases u : b.high with
    | false => rfl
    | true =>
      obtain ⟨j,_,_,r⟩ := growing u p
      exact False.elim ((Nat.lt_irrefl p) (r p ⟨h,fun t => by rw [add,e]⟩))
  intro h
  exact ⟨15,by decide,by rw [regularTime b h,show 15%15=0 by decide,origin]⟩

end Rule30.HeadLift
