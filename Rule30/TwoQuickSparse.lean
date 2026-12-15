import Rule30.TwoQuickBranch

/-!
Three samples suffice. Both sparse single-column tests, and the
two-tick test on columns 1 and 2, work for every mixer rail.
-/
namespace Rule30.Two.Quick.Sparse
open Rule30.Quick.Islands
open Rule30.Quick.Islands.Signal

def ones (X : Nat → Row) (t : Nat) :=
  X t 1 && X (t+5) 1 && X (t+22) 1

def zeros (X : Nat → Row) (t : Nat) :=
  !(X t 2 || X (t+17) 2 || X (t+25) 2)

def corner (X : Nat → Row) (t : Nat) :=
  !(X t 1 || X (t+1) 1 || X (t+1) 2)

def collect (a b c : Nat) :=
  ((a ||| b ||| c) ^^^ (2^240-1)) % 2^240

def mark (b : Bool) (d : Nat) := if b then 2^d else 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ a b v c d w : Bool,
    let p := stack 240 (slot a b v) (slot c d w)
    let e := (Op.mk a b).report v
    (p.1 &&& (p.1 >>> 5) &&& (p.1 >>> 22)) % 2^240=mark e 78 ∧
    collect p.2 (p.2 >>> 17) (p.2 >>> 25)=mark e 60 ∧
    collect p.1 (p.1 >>> 1) (p.2 >>> 1)=mark e 76 := by
  decide +kernel

variable {P : Plan} {V : Nat → Bool} {X : Nat → Row}

def pair (P : Plan) (V : Nat → Bool) (k : Nat) :=
  stack 240 (block (P k) (V k)) (block (P (k+1)) (V (k+1)))

theorem cover (h : series P V X) (k t : Nat) (l : t<480) :
    X (240*k+t) 1=(pair P V k).1.testBit t ∧
    X (240*k+t) 2=(pair P V k).2.testBit t := by
  simp only [pair,stack]
  by_cases a : t<240
  · rw [earlier a,earlier a]
    exact h k t a
  have b : 240≤t := by omega
  rw [later b,later b]
  have c := h (k+1) (t-240) (by omega)
  rwa [show 240*(k+1)+(t-240)=240*k+t by omega] at c

private theorem bit (b : Bool) (d i : Nat) :
    (mark b d).testBit i=(b && decide (i=d)) := by
  cases b <;> simp [mark,Nat.testBit_two_pow,eq_comm]

theorem within (h : series P V X) (k t : Nat) (l : t<240) :
    ones X (240*k+t)=((P k).report (V k) && decide (t=78)) ∧
    zeros X (240*k+t)=((P k).report (V k) && decide (t=60)) ∧
    corner X (240*k+t)=((P k).report (V k) && decide (t=76)) := by
  let p := pair P V k
  let e := (P k).report (V k)
  have q : (p.1 &&& (p.1 >>> 5) &&& (p.1 >>> 22)) % 2^240=mark e 78 ∧
      collect p.2 (p.2 >>> 17) (p.2 >>> 25)=mark e 60 ∧
      collect p.1 (p.1 >>> 1) (p.2 >>> 1)=mark e 76 :=
    checked _ _ _ _ _ _
  have a := congrArg (fun n : Nat => n.testBit t) q.1
  have b := congrArg (fun n : Nat => n.testBit t) q.2.1
  have c := congrArg (fun n : Nat => n.testBit t) q.2.2
  simp only [collect,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,bit,
    decide_eq_true l,Bool.true_and,Bool.xor_true,
    Nat.add_comm 1 t,Nat.add_comm 5 t,Nat.add_comm 17 t,Nat.add_comm 22 t,
    Nat.add_comm 25 t] at a b c
  simp only [ones,zeros,corner,Nat.add_assoc]
  rw [(cover h k t (by omega)).1,(cover h k t (by omega)).2,
    (cover h k (t+5) (by omega)).1,(cover h k (t+22) (by omega)).1,
    (cover h k (t+17) (by omega)).2,(cover h k (t+25) (by omega)).2,
    (cover h k (t+1) (by omega)).1,(cover h k (t+1) (by omega)).2]
  exact ⟨a,b,c⟩

theorem detect {d : Nat} {f : (Nat → Row) → Nat → Bool} (l : d<240)
    (a : ∀ k t, t<240 → f X (240*k+t)=((P k).report (V k) && decide (t=d))) (t : Nat) :
    f X t=true ↔ ∃ k,(P k).report (V k)=true ∧ t=240*k+d := by
  constructor
  · intro q
    have h := a (t/240) (t%240) (by omega)
    rw [Nat.div_add_mod,q,eq_comm,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨_,h.1,by omega⟩
  rintro ⟨k,q,rfl⟩
  rw [a _ _ l,q,decide_eq_true rfl]
  rfl

theorem ones_iff (h : series P V X) (t : Nat) :
    ones X t=true ↔ ∃ k,(P k).report (V k)=true ∧ t=240*k+78 :=
  detect (by decide) (fun _ _ l => (within h _ _ l).1) t

theorem zeros_iff (h : series P V X) (t : Nat) :
    zeros X t=true ↔ ∃ k,(P k).report (V k)=true ∧ t=240*k+60 :=
  detect (by decide) (fun _ _ l => (within h _ _ l).2.1) t

theorem corner_iff (h : series P V X) (t : Nat) :
    corner X t=true ↔ ∃ k,(P k).report (V k)=true ∧ t=240*k+76 :=
  detect (by decide) (fun _ _ l => (within h _ _ l).2.2) t

theorem positive (x y t : Nat) :
    ones (run (board x y)) t=true ↔ t=date x y+1 ∧ (x+y)%2=0 := by
  have h := installed x y
  rw [ones_iff (normal h)]
  by_cases l : t=0
  · subst t
    exact iff_of_false (by rintro ⟨k,_,a⟩;omega) (by omega)
  rw [show t=date x y+1 ↔ t-1=date x y by omega,←pulse,outputs h]
  apply exists_congr
  intro k
  exact and_congr .rfl (by omega)

theorem negative (x y t : Nat) :
    zeros (run (board x y)) t=true ↔ t+17=date x y ∧ (x+y)%2=0 := by
  have h := installed x y
  rw [zeros_iff (normal h),←pulse,outputs h]
  apply exists_congr
  intro k
  exact and_congr .rfl (by omega)

def four : Detector := ⟨0,[false,false,false,false],by decide⟩

private theorem flat (r : Row) :
    four.fires r ↔ r 0=false ∧ r 1=false ∧ r 2=false ∧ r 3=false := by
  constructor
  · exact fun h => ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,l⟩
  change i<4 at l
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d

theorem square (r : Row) (t : Nat) :
    four.fires (run r t) ↔ corner (run r) t=true := by
  rw [flat,corner,run]
  generalize run r t=u
  change (u 0=false ∧ u 1=false ∧ u 2=false ∧ u 3=false) ↔
    (!(u 1 || localRule (u 0) (u 1) (u 2) || localRule (u 1) (u 2) (u 3)))=true
  cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> decide

theorem four_iff {r : Row} {v : Bool} (h : State (rail P 0) v r) (t : Nat) :
    four.fires (run r t) ↔ watch.fires (run r (t+1)) := by
  rw [square,corner_iff (normal h),outputs h]
  apply exists_congr
  intro k
  exact and_congr .rfl (by omega)

theorem four_pulse (x y t : Nat) :
    four.fires (run (board x y) t) ↔ t+1=date x y ∧ (x+y)%2=0 := by
  rw [four_iff (installed x y),pulse]

end Rule30.Two.Quick.Sparse
