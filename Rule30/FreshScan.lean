import Rule30.Fresh
import Rule30.GrowingRead

/-!
Put the rotating background on a diagonal cut. Each four-symbol
transducer pass sees a periodic tail. A reset digit in that tail
makes two different incoming carries agree by the following digit.
Thus a finite word of deviations has a finite successor.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal

def ref (n : Nat) := pairAt ground n

theorem cells (x : Row) (n i : Nat) : pairAt x n i =
    (frame x (n+i) (-2*↑i-1),frame x (n+i) (-2*↑i)) := by
  simp only [pairAt,Carrier.ray,frame];congr 2 <;> omega

theorem periodic (n : Nat) : ref (n+3705)=ref n := by
  funext i
  rw [ref,ref,cells,cells,show n+3705+i=3705+(n+i) by omega,add,returns]

theorem spatial (n i : Nat) : ref n (i+3705)=ref n i := by
  rw [ref,cells,cells,show n+(i+3705)=3705+(n+i) by omega,add,returns,
    ground,iterate_ring,pattern,pattern,pattern,pattern]
  rw [show (-2*↑(i+3705:Nat)-1)%19=(-2*↑i-1)%19 by omega,
    show (-2*↑(i+3705:Nat))%19=(-2*↑i)%19 by omega]

/-- The interior recursion needs no hypothesis at either infinity. -/
theorem relay (x : Row) (n i : Nat) : pairAt x (n+1) (i+1)=
    send (pairAt x n (i+1)) (pairAt x (n+1) i) := by
  rw [cells,cells,cells,show n+1+(i+1)=n+(i+1)+1 by omega,show n+1+i=n+(i+1) by omega,
    add _ (n+(i+1)) 1,tick,tick]
  simp only [send,localRule]
  rw [show -2*↑(i+1:Nat)-1+1= -2*↑(i+1:Nat) by omega,
    show -2*↑(i+1:Nat)-1+2= -2*↑i-1 by omega,
    show -2*↑(i+1:Nat)+1= -2*↑i-1 by omega,show -2*↑(i+1:Nat)+2= -2*↑i by omega]

/-- At least one digit 01 per 3,705 consecutive positions.
At epochs 195*k the phase at position i=195*k-n is 5*k+2*n. -/
theorem reset_digit (n d : Nat) :
    ∃ i, d≤i ∧ i<d+3705 ∧ ref n (i+1)=(false,true) := by
  let r := (n+d)/195+1
  let k := r+((4*(6-2*↑n)-↑r : Int)%19).toNat
  let i := 195*k-n-1
  have a : n+d<195*k ∧ 195*k≤n+d+3705 := by unfold k r;omega
  refine ⟨i,by unfold i;omega,by unfold i;omega,?_⟩
  rw [ref,cells,show n+(i+1)=195*k by unfold i;omega,shifts,shifts,ground,pattern,pattern]
  rw [show (-2*↑(i+1:Nat)-1+15*↑k)%19=5 by unfold i k;omega,
    show (-2*↑(i+1:Nat)+15*↑k)%19=6 by unfold i k;omega]
  rfl

theorem sync (u q r : Digit) :
    send u (send (false,true) q)=send u (send (false,true) r) := by
  rcases u with ⟨a,b⟩;rcases q with ⟨c,d⟩;rcases r with ⟨e,f⟩
  decide +revert +kernel

def Tail (u v : Tape) (d : Nat) := ∀ i, d≤i → u i=v i

variable {x y : Row} {u v : Tape} {n d : Nat}

/-- This uniform bound does not presume a preselected command. -/
theorem Tail.next (e : Tail u (ref n) d) :
    Tail (turn u) (ref (n+1)) (d+3706) := by
  obtain ⟨i,lo,hi,r⟩ := reset_digit n d
  have sendRef (k : Nat) : ref (n+1) (k+1)=send (ref n (k+1)) (ref (n+1) k) := relay _ _ _
  have p : turn u (i+2)=ref (n+1) (i+2) := by
    rw [turn,turn,e _ (by omega),e _ (by omega),r,sendRef (i+1),sendRef i,r]
    exact sync _ _ _
  have a (k : Nat) : turn u (i+2+k)=ref (n+1) (i+2+k) := by
    induction k with
    | zero => exact p
    | succ k ih =>
      rw [← Nat.add_assoc,turn,e _ (by omega),ih]
      exact (relay _ _ _).symm
  intro k h
  simpa only [show i+2+(k-(i+2))=k by omega] using a (k-(i+2))

/-- In the opposite frame, every coordinate of the rotating driver
has an on-tick within one period. -/
theorem ray_on (j : Int) :
    ∃ k<3705, Carrier.ray ground k j=true := by
  let r := ((4*(6-j))%19).toNat
  refine ⟨195*r,by unfold r;omega,?_⟩
  rw [show Carrier.ray ground (195*r) j=frame ground (195*r) (j-2*↑(195*r:Nat)) by
        unfold Carrier.ray frame;congr 1;omega,
    shifts,ground,pattern,show (j-2*↑(195*r:Nat)+15*r)%19=6 by unfold r;omega]
  rfl

theorem ray_period : Carrier.ray ground 3705=ground := by
  funext i
  have p := congrFun returns (i-7410)
  change frame _ _ _=_ at p
  rw [frame,show i-7410+↑(3705:Nat)=i-↑(3705:Nat) by omega] at p
  refine p.trans ?_
  rw [ground,pattern,pattern,show (i-7410)%19=i%19 by omega]

theorem extend {j : Int} (a : Carrier.Agree j x ground) :
    Carrier.Agree (j+1) (Carrier.ray x 3705) ground := by
  obtain ⟨k,h,q⟩ := ray_on j
  have p : Carrier.Agree (j+1) (Carrier.ray x (k+1)) (Carrier.ray ground (k+1)) := by
    intro i hi
    by_cases l : i≤j
    · exact a.after _ i l
    rw [show i=j+1 by omega,Carrier.advance,Carrier.advance,a.after _ _ (by omega),
      a.after _ _ (by omega),Int.add_sub_cancel,q]
    simp [localRule]
  have z := p.after (3705-(k+1))
  rw [← Carrier.add,← Carrier.add,show k+1+(3705-(k+1))=3705 by omega,ray_period] at z
  exact z

theorem settled (a : Stock x (-↑d)) :
    Carrier.Agree 0 (Carrier.ray x (3705*(d+1))) ground := by
  have b (m : Nat) : Carrier.Agree (-(d:Int)-1+m) (Carrier.ray x (3705*m)) ground := by
    induction m with
    | zero =>
      intro i e
      simpa [Carrier.ray,run] using a i (by omega)
    | succ m ih =>
      rw [Nat.mul_succ,Carrier.add,show -(d:Int)-1+↑(m+1:Nat)= -(d:Int)-1+m+1 by omega]
      exact extend ih
  simpa only [show -(d:Int)-1+↑(d+1:Nat)=0 by omega] using b (d+1)

theorem initial (a : Stock x (-↑d)) :
    Tail (pairAt x 0) (ref 0) (3705*(d+1)) := by
  have p (m : Nat) : Carrier.ray ground (3705*m)=ground := by
    induction m with
    | zero => exact funext fun i => by simp [Carrier.ray,run]
    | succ m ih => rw [Nat.mul_succ,Carrier.add,ih,ray_period]
  intro i hi
  have h := (settled a).after (i-3705*(d+1))
  rw [← p (d+1)] at h
  rw [← Carrier.add,← Carrier.add,show 3705*(d+1)+(i-3705*(d+1))=i by omega] at h
  simp only [pairAt,ref,Nat.zero_add]
  rw [h _ (by omega),h _ (by omega)]

/-- For the unedited interface the transient consists of one digit. -/
theorem one : Tail (pairAt start 0) (ref 0) 1 := by
  have h : Carrier.Agree 0 (Carrier.ray start 1) (Carrier.ray ground 1) := by
    intro j hj
    by_cases l : j<0
    · exact (show Carrier.Agree (-1) start ground from fun _ e => stock _ (by omega)).after _ j (by omega)
    rw [show j=0 by omega]
    decide +kernel
  intro i hi
  have z := h.after (i-1)
  rw [← Carrier.add,← Carrier.add,show 1+(i-1)=i by omega] at z
  simp only [pairAt,ref,Nat.zero_add]
  rw [z _ (by omega),z _ (by omega)]

end Rule30.Rotor.Fresh
