import Rule30.WatchHeadRoutePair

/-!
The seven data bits are literal cells at sweep boundaries. In the
ordinary run one of Y and Z is complemented. A separate single-cell
change of the computed selector exchanges their roles.
-/
namespace Rule30.HeadRoute.Pair
open Ruler (frame add)
open Quad.Compact (Suffix)
open Packet (evolve)

def Config (s : Data) (x : Row) := Suffix x (-31) (word s)

def row (s : Data) : Row := fun j =>
  if j< -31 then false else (word s).testBit (j+31).toNat

def turn (s : Data) : Nat → Data
  | 0 => s
  | n+1 => advance (turn s n)

def altered (x : Row) : Row := fun j => if j= -25 then !x j else x j

variable {s : Data} {x : Row}

theorem init (s : Data) : Config s (row s) := by
  intro i
  rw [row,if_neg (by omega),show (-31+↑i+31:Int).toNat=i by omega]

theorem finite (s : Data) (j : Int) (out : j< -31 ∨ 2<j) : row s j=false := by
  rw [row]
  split
  · rfl
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_size s)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem later {a : Nat} {j : Int} (h : Suffix x j a) (n : Nat) :
    Suffix (frame x n) j (evolve a n) := by
  intro i
  rw [h.after,frame,show j+↑n+↑i=j+↑i+↑n by omega]

theorem Config.step (h : Config s x) : Config (advance s) (frame x 2048) := by
  have q := later h 2048
  rwa [transition] at q

private theorem bit0 (u : Bool) (s : Data) : (extended u s).testBit 0=u := by
  have e (n : Nat) (a : Bool) : (2*n+a.toNat).testBit 0=a := by
    cases a <;> simp
  exact e _ _

private theorem div2 (u : Bool) (s : Data) : extended u s/2=word s := by
  have e (n : Nat) (a : Bool) : (2*n+a.toNat)/2=n := by
    cases a <;> simp <;> omega
  exact e _ _

theorem Config.extra (h : Config s x) :
    frame x 2048 (-32)=(x (-32) ^^ emit s) := by
  have q : Suffix x (-32) (extended (x (-32)) s) := by
    rintro (_|i)
    · exact bit0 _ _
    rw [Nat.testBit_succ,div2,h]
    congr 1
    omega
  have u := later q 2048
  rw [transition_ext] at u
  exact (u 0).symm.trans (bit0 _ _)

theorem Config.forever (h : Config s x) (n : Nat) :
    Config (turn s n) (frame x (2048*n)) := by
  induction n with
  | zero => rwa [turn,Nat.mul_zero,Ruler.origin]
  | succ n ih => rw [turn,Nat.mul_succ,add];exact ih.step

private theorem high (s : Data) :
    word s >>> 5=(1+2*s.a.toNat+4*s.b.toNat)*2^26 := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

theorem Config.header (h : Config s x) : ∀ k> -27, x k=command s.a s.b k := by
  have e : ∀ a b : Bool, ∀ i : Fin 29,
      ((1+2*a.toNat+4*b.toNat)*2^26).testBit i.val=command a b (-26+↑i.val) := by
    decide +kernel
  intro k hk
  let i := (k+26).toNat
  rw [←show -31+↑(5+i:Nat)=k by unfold i;omega,←h,←Nat.testBit_shiftRight,high]
  by_cases p : i<29
  · have q := e s.a s.b ⟨i,p⟩
    rw [show -31+↑(5+i:Nat)= -26+↑i by omega]
    exact q
  rw [(fields _ _).2.2.2 _ (.inr (by omega))]
  have q (a b : Bool) : (1+2*a.toNat+4*b.toNat)*2^26<2^29 := by decide +revert +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (q _ _)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Config.ready (h : Config s x) : Ready s.a s.b 9 x := by
  rw [ready_iff,depth,farDepths.2,recordDepth]
  split <;> exact h.header

private theorem values (s : Data) :
    (word s).testBit 4=s.y ∧ (word s).testBit 3=s.s ∧
    (word s).testBit 2=s.z ∧ (word s).testBit 1=s.w ∧ (word s).testBit 0=s.v := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

theorem Config.values (h : Config s x) :
    x (-27)=s.y ∧ x (-28)=s.s ∧ x (-29)=s.z ∧ x (-30)=s.w ∧ x (-31)=s.v := by
  obtain ⟨y,t,z,w,v⟩ := Pair.values s
  exact ⟨(h 4).symm.trans y,(h 3).symm.trans t,(h 2).symm.trans z,
    (h 1).symm.trans w,(h 0).symm.trans v⟩

private theorem smaller (s : Data) : (word s >>> 1) >>> 1=cut s := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

private theorem cropped (h : Config s x) : Suffix x (-29) (cut s) := by
  have q := (show Suffix x (-31) (word s) from h).shift.shift
  rw [smaller] at q
  exact q

private theorem at15 (s : Data) :
    (evolve (cut s) 15).testBit 4=(!s.g) ∧
    (evolve (cut s) 15).testBit 0=(s.z ^^ (!s.y || s.s)) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

/-- The NAND of two independent upper cells and the early read
of the data registers are simultaneous. -/
theorem Config.read (h : Config s x) :
    frame x 15 (-25)=(!s.g) ∧ frame x 15 (-29)=(s.z ^^ (!s.y || s.s)) := by
  have q := later (cropped h) 15
  have k := at15 s
  exact ⟨(q 4).symm.trans k.1,(q 0).symm.trans k.2⟩

/-- One bit of the computed NAND chooses one of the two physical
records, complementing exactly that record. -/
theorem Config.write (h : Config s x) :
    let b := frame x 15 (-25)
    let y := frame x 2048
    y (-27)=(x (-27) ^^ !b) ∧ y (-29)=(x (-29) ^^ b) := by
  dsimp only
  rw [h.step.values.1,h.step.values.2.2.1,h.values.1,h.values.2.2.1,h.read.1,
    Bool.not_not]
  exact ⟨rfl,rfl⟩

private theorem flip_suffix {w : Nat} (h : Suffix x (-29) w) :
    Suffix (altered x) (-29) (w ^^^ 16) := by
  intro i
  rw [Nat.testBit_xor,h,show 16=2^4 by decide,Nat.testBit_two_pow,altered]
  by_cases p : i=4
  · subst i;simp
  simp [p,Ne.symm p,show -29+↑i≠(-25:Int) by omega]

private theorem rerouted (s : Data) :
    (redirected s).testBit 2=(s.y ^^ !s.g) ∧
    (redirected s).testBit 1=(s.s ^^ !s.g) ∧
    (redirected s).testBit 0=(s.z ^^ s.g) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

/-- A separate diagnostic. Flip only ray −25 at tick 15. Both
data outcomes reverse, for every choice of the two initial record
bits and the other three registers. No further reset is assumed on
this edited copy. -/
theorem Config.exchange (h : Config s x) :
    let y := frame (altered (frame x 15)) 2033
    y (-27)=(!frame x 2048 (-27)) ∧ y (-29)=(!frame x 2048 (-29)) := by
  have q := later (flip_suffix (later (cropped h) 15)) 2033
  change Suffix _ (-29) (evolve (flip s) 2033) at q
  rw [flipped] at q
  have y := (q 2).symm.trans (rerouted s).1
  have z := (q 0).symm.trans (rerouted s).2.2
  have e (a b : Bool) : (a ^^ !b)=(!(a ^^ b)) := by decide +revert +kernel
  dsimp only
  rw [h.step.values.1,h.step.values.2.2.1]
  exact ⟨y.trans (e _ _),z.trans (by change (s.z ^^ s.g)=(!(s.z ^^ !s.g));rw [e,Bool.not_not])⟩

end Rule30.HeadRoute.Pair
