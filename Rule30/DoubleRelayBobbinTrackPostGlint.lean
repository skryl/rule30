import Rule30.CenterMasks

/-! A stationary five-cell alarm on the 28-site westbound carrier.
The first discrepancy, on any of four eligible diagonals per period,
survives at light speed regardless of the entire suffix to its east. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint
open Center.Reverse (word)
open Center (word_bit)
set_option Elab.async false

/-- A rotation of the 28-site carrier of ForwardLoom.Rigidity. -/
def base (j : Int) := (0x62d93f : Nat).testBit (j%28).toNat
def tide (t : Nat) : Row := fun j => base (j-6*↑t)
def front (d t : Nat) : Int := 9+↑d-↑t
def Edge (x : Row) (d t : Nat) :=
  (∀j<front d t,run x t j=tide t j) ∧ run x t (front d t)≠tide t (front d t)

/-- First discrepancy reaches site 9 at tick d. Its position at
time t is prescribed but the rest of the eastern row is free. -/
structure Contact (x : Row) (d s : Nat) : Prop where
  before : s≤d
  lane : (9+d)%7=0
  edge : Edge x d s

theorem same {i j : Int} (h : i%28=j%28) : base i=base j := by rw [base,base,h]

private theorem tick (i : Int) :
    localRule (base (i-1)) (base i) (base (i+1))=base (i-6) := by
  have f : ∀ j : Fin 28,
      localRule (base (j.val-1)) (base j.val) (base (j.val+1))=base (j.val-6) := by
    decide +kernel
  let k : Fin 28 := ⟨(i%28).toNat,by omega⟩
  have z : (k.val : Int)=i%28 := by unfold k;simp;omega
  rw [same (j:=k.val-1) (by omega),same (i:=i) (j:=k.val) (by omega),
      same (i:=i+1) (j:=k.val+1) (by omega),same (i:=i-6) (j:=k.val-6) (by omega)]
  exact f k

theorem advance (t : Nat) : Rule30.step (tide t)=tide (t+1) := by
  funext i
  simp only [Rule30.step,tide]
  rw [show i-1-6*↑t=i-6*↑t-1 by omega,show i+1-6*↑t=i-6*↑t+1 by omega,tick]
  congr 1
  omega

theorem control (s t : Nat) : run (tide s) t=tide (s+t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,advance,Nat.add_assoc]

theorem time {s t : Nat} (h : s%14=t%14) : tide s=tide t := by
  funext i
  exact same (by omega)

theorem guard (i : Int) (h : i%7=6) : base i=false := by
  unfold base
  have z : i%28=6 ∨ i%28=13 ∨ i%28=20 ∨ i%28=27 := by omega
  rcases z with z|z|z|z <;> rw [z] <;> decide

variable {x : Row} {d s t : Nat}

theorem travel (h : Contact x d s) (a : s≤t) : Edge x d t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction k with
  | zero => exact h.edge
  | succ k ih =>
    let t := s+k
    change Edge x d (t+1)
    change Edge x d t at ih
    have m : front d (t+1)=front d t-1 := by unfold front;omega
    rw [Edge,run,←advance,m]
    constructor
    · intro j l
      rw [Rule30.step,Rule30.step,ih.1 _ (by omega),ih.1 _ (by omega),ih.1 _ (by omega)]
    have z : tide t (front d t-1)=false := by
      have := h.lane
      apply guard
      unfold front
      omega
    rw [Rule30.step,Rule30.step,Int.sub_add_cancel,ih.1 _ (by omega),ih.1 _ (by omega),
        z,localRule,localRule,Bool.false_or,Bool.false_or]
    intro e
    exact ih.2 (Bool.xor_right_inj.mp e)

/-- The mask reads exactly sites 0, 1, 3, 8 and 9. -/
def sample (x : Row) := word x 0 10 &&& 779
def valid (w : Nat) := [2,8,259,267,521,523,768,769,770].contains w
def alarm (x : Row) (t : Nat) := !valid (sample (run x t))

theorem select {x y : Row} (h : ∀j : Int, j=0 ∨ j=1 ∨ j=3 ∨ j=8 ∨ j=9 → x j=y j) :
    sample x=sample y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [sample,Nat.testBit_and]
  by_cases p : i<10
  · rw [word_bit _ _ p,word_bit _ _ p]
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
    rcases q with q|q|q|q|q|q|q|q|q|q <;> subst i <;>
      first | rw [h _ (by omega)] | change (_ && false) = (_ && false); simp
  have z : (779 : Nat).testBit i=false := Nat.testBit_lt_two_pow (by
    have : 2^10≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    omega)
  rw [z,Bool.and_false,Bool.and_false]

theorem waiting (t : Nat) : valid (sample (tide t))=true := by
  have f : ∀ i : Fin 14, valid (sample (tide i.val))=true := by decide +kernel
  rw [time (t:=t%14) (by simp)]
  exact f ⟨_,by omega⟩

theorem quiet (t : Nat) : alarm base t=false := by
  have z : base=tide 0 := by funext j;simp [tide]
  rw [alarm,z,control,waiting]
  rfl

/-- Before arrival no sampled cell has changed. -/
theorem early (h : Contact x d s) (a : s≤t) (b : t<d) : alarm x t=false := by
  rw [alarm,select (y:=tide t) (fun j l => (travel h a).1 j (by unfold front;omega)),waiting]
  rfl

private def flip (y : Row) : Row := fun j => if j=9 then !(y j) else y j

theorem hit (h : Contact x d s) : alarm x d=true := by
  have e := travel h h.before
  rw [Edge,show front d d=9 by unfold front;omega] at e
  have q : sample (run x d)=sample (flip (tide d)) := by
    apply select
    intro j p
    rw [flip]
    split
    · rename_i z
      subst j
      exact Bool.eq_not_of_ne e.2
    exact e.1 _ (by omega)
  have f : ∀ i : Fin 14, (9+i.val)%7=0 → valid (sample (flip (tide i.val)))=false := by
    decide +kernel
  have lane := h.lane
  rw [alarm,q,time (t:=d%14) (by simp),f ⟨d%14,by omega⟩ (by dsimp;omega)]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint
