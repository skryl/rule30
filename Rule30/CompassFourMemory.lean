import Rule30.CompassFourPeriod
import Rule30.Center

/-!
Every four-bit program on its ordinary blank-tail seed drives
unboundedly many fresh storage rays. At returns of the register,
the nearest newly high ray determines the next storage address.
A fixed set of n of these bits determines the high count modulo
2^n given the current phase of the low register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Memory
open Ruler
open Arithmetic (Tape Transform Unitriangular iterate)
open Odometer (Clock blank)

def memory (x : Row) : Tape := fun i => x (-1-↑i)

def attach (k : Key) (s : State) (v : Tape) : Row := fun j =>
  if j<0 then v (-1-j).toNat else layout k s j.toNat

def pass (k : Key) (s : State) (r : Nat) : Transform :=
  fun v => memory (frame (attach k s v) (512*r))

def snapshot (k : Key) (s : State) (n : Nat) := frame (seed k s) (512*n)

variable (k : Key) (s : State)

theorem attach.here (v : Tape) (i : Nat) :
    attach k s v (-1-i)=v i := by
  rw [attach,if_pos (by omega),show ((-1:Int)-(-1-↑i)).toNat=i by omega]

theorem pass.lawful (r : Nat) : Unitriangular (pass k s r) := by
  intro u v i e
  have right : ∀ j> -1-(i:Int), attach k s u j=attach k s v j := by
    intro j hj
    simp only [attach]
    split
    · exact e _ (by omega)
    rfl
  rw [pass,pass,memory,memory,toggle right,attach.here,attach.here]
  simp [Bool.xor_assoc]

theorem snapshot.ready (n : Nat) : Ready (snapshot k s (16*n)) k s := by
  induction n with
  | zero => simp only [snapshot,Nat.mul_zero,origin];exact seed.ready _ _
  | succ n ih =>
    have a := ih.forever 16
    rw [period] at a
    rw [Nat.mul_succ,snapshot,Nat.mul_add,add]
    exact a

theorem snapshot.assembled (n : Nat) :
    attach k s (memory (snapshot k s (16*n)))=snapshot k s (16*n) := by
  funext j
  rw [attach]
  split
  · rw [memory,show (-1:Int)-↑(-1-j).toNat=j by omega]
  · have h := snapshot.ready k s n j.toNat
    rw [Int.toNat_of_nonneg (by omega)] at h
    exact h.symm

theorem snapshot.after (n r : Nat) :
    memory (snapshot k s (16*n+r))=pass k s r (memory (snapshot k s (16*n))) := by
  rw [pass,snapshot.assembled,snapshot,Nat.mul_add,add]
  rfl

theorem returns (n : Nat) :
    iterate (pass k s 16) n blank=memory (snapshot k s (16*n)) := by
  induction n with
  | zero =>
    funext i
    simp [snapshot,origin,iterate,memory,seed,blank,show (-1:Int)-i<0 by omega]
  | succ n ih =>
    change pass k s 16 (iterate (pass k s 16) n blank)=_
    rw [ih,Nat.mul_succ,snapshot.after]

def source (s : State) : Nat := if s.c then 0 else if s.a then 1 else 2

theorem first : Center.Edge (seed k s) (source s) := by
  have a := seed.ready k s
  constructor
  · rw [a,source]
    cases c : s.c <;> cases b : s.a <;> simp [layout,c,b]
  intro j hj
  by_cases neg : j<0
  · exact seed.blank _ _ _ (.inl neg)
  have low : j=0 ∨ j=1 := by
    unfold source at hj
    split at hj
    · omega
    split at hj <;> omega
  rcases low with rfl|rfl
  · have c : s.c=false := by unfold source at hj;split at hj <;> simp_all
    exact (a 0).trans c
  have b : s.a=false := by
    unfold source at hj
    split at hj
    · omega
    split at hj
    · omega
    simp_all
  exact (a 1).trans b

theorem snapshot.blank (n : Nat) (j : Int) (out : j< -1024*(n:Int) ∨ 54≤j) :
    snapshot k s n j=false := by
  rcases out with lt|hi
  · exact ((first k s).after (512*n)).2 _ (by omega)
  have h := (seed.ready k s).forever n j.toNat
  rw [layout.blank _ _ _ (by omega),Int.toNat_of_nonneg (by omega)] at h
  exact h

def limit (s : State) (i : Nat) := 16384*2^i-1-source s

theorem live (i : Nat) :
    iterate (pass k s 16) (2^i) blank (limit s i)=true := by
  have lo : source s ≤ 2 := by
    unfold source
    split
    · omega
    split <;> omega
  have pos := Nat.two_pow_pos i
  rw [returns,memory,snapshot,frame,
    show (-1:Int)-↑(limit s i)+↑(512*(16*2^i):Nat)=↑(source s)-↑(512*(16*2^i):Nat)
      by unfold limit;omega]
  exact ((first k s).after _).1

def clock : Clock where
  step := pass k s 16
  lawful := pass.lawful k s 16
  bound := limit s
  live := live k s

def ray (i : Nat) := (-1:Int)-↑((clock k s).tap i)

theorem fresh (i : Nat) :
    -↑(16384*2^i:Nat)≤ray k s i ∧ ray k s i≤ -1-(i:Int) ∧
    ray k s (i+1)<ray k s i := by
  have low : i ≤ (clock k s).tap i := by
    induction i with
    | zero => omega
    | succ i ih => have := (clock k s).grows i;omega
  have high := (clock k s).bounded i
  change (clock k s).tap i≤limit s i at high
  have pos := Nat.two_pow_pos i
  have step := (clock k s).grows i
  unfold limit at high
  unfold ray
  omega

theorem read_at (n r i : Nat) :
    snapshot k s (16*n+r) (ray k s i)=(clock k s).sample (pass k s r) n i := by
  have e := congrFun (snapshot.after k s n r) ((clock k s).tap i)
  rw [← returns] at e
  simpa only [memory,ray,Clock.sample,Clock.state,clock] using e

/-- Flip and preserve properties hold even between full register
returns. The lower program need never be reset for the comparison. -/
theorem carry (m r i : Nat) :
    snapshot k s (16*(m+2^i)+r) (ray k s i)=(!snapshot k s (16*m+r) (ray k s i)) ∧
    ∀ j<i, snapshot k s (16*(m+2^i)+r) (ray k s j)=snapshot k s (16*m+r) (ray k s j) := by
  constructor
  · rw [read_at,read_at,(clock k s).flip (pass.lawful k s r)]
  intro j hj
  rw [read_at,read_at,(clock k s).preserve (pass.lawful k s r) m hj]

def high (x : Row) (r w : Nat) :=
  (clock k s).decode (pass k s r) (memory x) w

theorem decode (n r w : Nat) : high k s (snapshot k s (16*n+r)) r w=n%2^w := by
  apply (clock k s).read (pass.lawful k s r)
  exact fun i _ => read_at k s n r i

theorem high.locality {x y : Row} (r w : Nat)
    (same : ∀ i<w, x (ray k s i)=y (ray k s i)) :
    high k s x r w=high k s y r w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have low := ih (fun i hi => same i (by omega))
    have atW := same w (by omega)
    unfold high at *
    unfold ray at atW
    rw [Clock.decode,Clock.decode,low]
    simp only [memory,atW]

end Rule30.Rotor.Front.Pair.Compass.Four.Memory
