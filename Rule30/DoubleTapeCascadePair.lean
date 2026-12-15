import Rule30.DoubleTapeCascadeTimer

/-! Two spatial magnitudes transfer one unit per checkpoint while
keeping a third, arbitrary-width operand. The first right zero fires
the borrow chain. A single raw ray then reports joint zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def offset (k w : Nat) : Int := 202*(scale k*w+1)+16*k

def machine (w l n : Nat) (ds : List Digit) : Row := fun j =>
  if j<offset ds.length w+floorRay ds.length then
    clear (stock 0) (leftCell (scale ds.length*l)) j
  else load ds n (j-offset ds.length w)

structure Tape (x : Row) (o : Int) (l n : Nat) (ds : List Digit) : Prop where
  left : Bank x (scale ds.length*l)
  right : Ready (shift x o) ds n
  apart : leftCell (scale ds.length*l)+1<o+floorRay ds.length

variable {x : Row} {o : Int} {w l n m k : Nat} {ds : List Digit}

theorem machine.ready (w l n : Nat) (ds : List Digit) (le : l≤w) :
    Tape (machine w l n ds) (offset ds.length w) l n ds := by
  have room : leftCell (scale ds.length*l)+1<offset ds.length w+floorRay ds.length := by
    have order := Nat.mul_le_mul_left (scale ds.length) le
    unfold floorRay offset leftCell
    omega
  refine ⟨(Bank.install (x:=stock 0) (fun _ _ => rfl)).copy ?_,(load.ready ds n).copy ?_,room⟩
  · intro j hi
    exact if_pos (by omega)
  intro j hi
  rw [shift,machine,if_neg (by omega),Int.add_sub_cancel]

theorem Tape.run (s : Tape x o l n ds) (le : m≤n) :
    let t := period ds.length*m
    Tape (Rule30.run x t) (o+t) (l+m) (n-m) ds := by
  let t := period ds.length*m
  have time : t=2020*(scale ds.length*m) := Nat.mul_assoc _ _ _
  have left := s.left.grow (scale ds.length*m)
  rw [←time,←Nat.mul_add] at left
  have right := s.right.restore le
  have eq : frame (shift x o) t=shift (Rule30.run x t) (o+t) := by
    funext j
    rw [move,shift,frame,shift,Int.add_assoc]
  rw [eq] at right
  have gap := s.apart
  refine ⟨left,right,?_⟩
  rw [Nat.mul_add]
  unfold leftCell at *
  omega

theorem Tape.leftWrite (s : Tape x o l n ds) (lt : m<l) :
    let j := leftCell (scale ds.length*m)
    x j=true ∧ Tape (clear x j) o m n ds := by
  have room := s.apart
  have small := Nat.mul_lt_mul_of_pos_left lt (scale.pos ds.length)
  obtain ⟨u,v⟩ := s.left.shorten small
  refine ⟨u,v,s.right.copy ?_,by unfold leftCell at *;omega⟩
  intro i hi
  rw [shift,clear,if_neg (by unfold leftCell at *;omega)]
  rfl

theorem Tape.rightWrite (s : Tape x o l n ds) (lt : m<n) :
    let j := marker (scale ds.length*m)+o
    x j=true ∧ Tape (clear x j) o l m ds := by
  have room := s.apart
  obtain ⟨u,v⟩ := s.right.shorten lt
  have eq : shift (clear x (marker (scale ds.length*m)+o)) o=
      clear (shift x o) (marker (scale ds.length*m)) := by
    funext j
    simp only [shift,clear,Int.add_left_inj]
  rw [←eq] at v
  refine ⟨u,s.left.copy ?_,v,room⟩
  intro j hi
  exact if_neg (by unfold marker floorRay at *;omega)

/-- The active branch handles the zero value separately. At zero
the digit cells wrap and the final borrow is true. -/
theorem Tape.sample (s : Tape x o l n ds) (le : m≤n) :
    let k := ds.length
    let t := period k*m
    let y := Rule30.run x t
    let z := frame (shift y (o+t)) 1
    Tape y (o+t) (l+m) (n-m) ds ∧
    y 200=decide (l+m≠0) ∧ z 200=decide (m=n) ∧
    Train z 200 ds ∧ opening z 200 k=value ds ∧
    last z 200 k=decide (m=n ∧ value ds=0) ∧
    closing z 200 k+(z 200).toNat=value ds+4^k*(last z 200 k).toNat := by
  have now := s.run le
  obtain ⟨u,v⟩ := now.right.launch
  obtain ⟨a,b,c⟩ := v.correct
  have pos := Nat.ne_of_gt (scale.pos ds.length)
  rw [decide_eq_decide.mpr (by omega : n-m=0 ↔ m=n)] at u
  refine ⟨now,now.left.test.trans (decide_eq_decide.mpr ?_),u,v,a,b.trans ?_,c⟩
  · simp [Nat.mul_eq_zero,pos]
  rw [u,Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]

theorem machine.run (w l n b k : Nat) (room : l≤w) (small : b<4^k) (m : Nat) (le : m≤n) :
    let ds := digits b k
    let t := period k*m
    let y := Rule30.run (machine w l n ds) t
    let z := frame (shift y (offset k w+t)) 1
    Tape y (offset k w+t) (l+m) (n-m) ds ∧
    y 200=decide (l+m≠0) ∧ z 200=decide (m=n) ∧
    Train z 200 ds ∧ opening z 200 k=b ∧
    last z 200 k=decide (m=n ∧ b=0) ∧
    closing z 200 k+(z 200).toNat=b+4^k*(last z 200 k).toNat := by
  have s := (machine.ready w l n (digits b k) room).sample le
  simpa only [digits.length,digits.valueOf b k small] using s

/-- For unrestricted magnitudes a sufficiently wide finite body
always exists. Width is chosen from b, independently of the timer. -/
theorem unrestricted (w l n b : Nat) (room : l≤w) :
    ∃ k, ∀ m≤n,
      let t := period k*m
      let y := Rule30.run (machine w l n (digits b k)) t
      let z := frame (shift y (offset k w+t)) 1
      Tape y (offset k w+t) (l+m) (n-m) (digits b k) ∧
      opening z 200 k=b ∧ z 200=decide (m=n) ∧
      last z 200 k=decide (m=n ∧ b=0) ∧
      (m<n → closing z 200 k=b) ∧
      (m=n → 0<b → closing z 200 k+1=b) := by
  have wide (i : Nat) : i<4^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ];omega
  refine ⟨b+1,?_⟩
  intro m le
  have small : b<4^(b+1) := Nat.lt_trans (Nat.lt_succ_self _) (wide _)
  obtain ⟨a,_,u,_,v,w,r⟩ := machine.run w l n b (b+1) room small m le
  refine ⟨a,v,u,w,?_,?_⟩
  · intro lt
    rw [u,w,decide_eq_false (by omega : m≠n),
      decide_eq_false (by omega : ¬(m=n ∧ b=0))] at r
    simpa using r
  intro eq pos
  rw [u,w,decide_eq_true eq,decide_eq_false (by omega : ¬(m=n ∧ b=0))] at r
  simpa using r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
