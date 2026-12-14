import Rule30.CompassDuplexCarry

/-!
The physical taps, or one column sampled at increasing delays,
decode every signed residue. The reader is calibrated separately
for each pair of persistent control bits. Its geometry and
decoding rule are independent of the current value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler
open Arithmetic (Tape)

def memory (b e : Bool) (y : Int) := page b e (orient b y)

theorem memory.jump (b e : Bool) (y : Int) (i : Nat) :
    Rightmost (memory b e (y+↑(2^i:Nat))) (memory b e y) (ray b e i) := by
  cases b with
  | true => exact Duplex.jump true e y i
  | false =>
    have a := Duplex.jump false e (-(y+↑(2^i:Nat))) i
    rw [show -(y+↑(2^i:Nat))+↑(2^i:Nat)= -y by omega] at a
    exact ⟨Ne.symm a.1,fun _ h => (a.2 _ h).symm⟩

theorem memory.preserve (b e : Bool) (y : Int) (i : Nat) (m : Int) :
    ∀ j>ray b e i, memory b e (y+↑(2^i:Nat)*m) j=memory b e y j := by
  intro j hj
  have step (z : Int) : memory b e (z+↑(2^i:Nat)) j=memory b e z j :=
    (memory.jump b e z i).2 j hj
  obtain ⟨n,rfl|rfl⟩ : ∃ n : Nat, m=↑n ∨ m= -↑n := ⟨_,Int.natAbs_eq m⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,Int.mul_add,Int.mul_one,
        ← Int.add_assoc,step,ih]
  induction n with
  | zero => simp
  | succ n ih =>
    let k := (↑(2^i:Nat):Int)
    have h := step (y+k*(-↑(n+1:Nat)))
    rw [show k*(-↑(n+1:Nat))=k*(-↑n)-k by
      rw [show -(↑(n+1:Nat):Int)= -↑n-1 by omega,Int.mul_sub,Int.mul_one],
      show y+(k*(-↑n)-k)+↑(2^i:Nat)=y+k*(-↑n) by unfold k;omega] at h
    rw [show -(↑(n+1:Nat):Int)= -↑n-1 by omega,Int.mul_sub,Int.mul_one]
    exact h.symm.trans ih

def residue (y : Int) (w : Nat) := (y%↑(2^w:Nat)).toNat

theorem residue.rank (y : Int) (w : Nat) : (↑(residue y w):Int)=y%↑(2^w:Nat) := by
  have := Nat.two_pow_pos w
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue.step (y : Int) (w : Nat) :
    residue y (w+1)=residue y w ∨ residue y (w+1)=residue y w+2^w := by
  let p := (↑(2^w:Nat):Int)
  let r := y%(p*2)
  have pos : 0<p := by have := Nat.two_pow_pos w;unfold p;omega
  have lo : 0≤r := Int.emod_nonneg _ (by omega)
  have hi : r<p*2 := Int.emod_lt_of_pos _ (by omega)
  have h : r%p=y%p := Int.emod_emod_of_dvd _ ⟨2,rfl⟩
  have a : (↑(residue y (w+1)):Int)=r := by
    rw [residue.rank,Nat.pow_succ,Int.ofNat_mul]
    rfl
  have c : (↑(residue y w):Int)=y%p := residue.rank y w
  by_cases t : r<p
  · rw [Int.emod_eq_of_lt lo t] at h
    omega
  have g : r%p=r-p := by
    have g := Int.add_mul_emod_self_left (r-p) p 1
    rw [show r-p+p*1=r by omega,Int.emod_eq_of_lt (a:=r-p) (by omega) (by omega)] at g
    exact g
  rw [g] at h
  unfold p at *
  omega

theorem memory.normal (b e : Bool) (y : Int) (w : Nat) (j : Int) (hj : ray b e w<j) :
    memory b e y j=memory b e (residue y w) j := by
  rw [residue.rank]
  have h := preserve b e (y%↑(2^w:Nat)) w (y/↑(2^w:Nat)) j hj
  rwa [Int.emod_add_ediv] at h

abbrev Probe := Bool → Bool → Nat → Nat
def cells : Probe := fun _ _ _ => 0
def serial : Probe := index

def sense (p : Probe) (x : Row) (b e : Bool) : Tape := fun i =>
  frame x (p b e i) (ray b e i)

def bit (p : Probe) (b e : Bool) (y : Int) := sense p (memory b e y) b e

theorem bit.flip (p : Probe) (b e : Bool) (y : Int) (i : Nat) :
    bit p b e (y+↑(2^i:Nat)) i=(!bit p b e y i) := by
  have d := (front (memory.jump b e y i) (p b e i)).1
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ d

theorem bit.periodic (p : Probe) (b e : Bool) (y : Int) (i : Nat) :
    bit p b e y i=bit p b e (residue y (i+1)) i := by
  have a := grows b e i
  exact same (a:=ray b e i) (fun j hj => memory.normal b e y (i+1) j (by omega))
    (p b e i) _ (by omega)

/-- Calibration needs only nonnegative page numbers, even when
the logical value or the chosen direction is negative. -/
theorem bit.forward (p : Probe) (b e : Bool) (y : Int) (i : Nat) :
    bit p b e y i=
      frame (seed b e) (310*residue (orient b y) (i+1)+p b e i) (ray b e i) := by
  let z := orient b y
  have g := grows b e i
  have eq : ∀ j≥ray b e i, page b e z j=page b e ↑(residue z (i+1)) j := by
    intro j hj
    let k := (↑(2^(i+1):Nat):Int)
    have d := memory.preserve b e (orient b (z%k)) (i+1) (orient b (z/k)) j (by omega)
    have c : orient b (orient b (z%k)+k*orient b (z/k))=z := by
      cases b <;> simp only [orient,if_true,if_false,Bool.false_eq_true,Int.mul_neg] <;>
        have h := Int.emod_add_ediv z k <;> omega
    have r : orient b (orient b (z%k))=z%k := by unfold orient;split <;>omega
    rw [residue.rank]
    unfold memory at d
    rw [c,r] at d
    exact d
  rw [add,← page.pos]
  exact same eq (p b e i) _ (by omega)

def recover (p : Probe) (b e : Bool) (u : Tape) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let y := recover p b e u i
    if bit p b e y i=u i then y else y+2^i

theorem recover.exact (p : Probe) (b e : Bool) (y : Int) (u : Tape)
    (w : Nat) (h : ∀ i<w, u i=bit p b e y i) :
    recover p b e u w=residue y w := by
  induction w with
  | zero => simp [recover,residue]
  | succ i ih =>
    rw [recover,ih (fun j hj => h j (by omega)),h i (by omega),bit.periodic p b e y i]
    rcases residue.step y i with d|d
    · simp [d]
    rw [d,Int.natCast_add,bit.flip]
    simp

def capture (s : State) (n : Nat) (p : Probe) : Tape := fun i =>
  let t := 310*n+p s.b s.e i
  run (install s) t (position s+t+ray s.b s.e i)

theorem capture.raw (s : State) (n i : Nat) :
    capture s n cells i=run (install s) (310*n) (position s+↑(310*n:Nat)+ray s.b s.e i) := by
  simp [capture,cells]

theorem capture.serial (s : State) (n i : Nat) :
    capture s n Duplex.serial i=
      run (install s) (310*n+index s.b s.e i) (position s+↑(310*n:Nat)+8) := by
  rw [capture]
  simp only [Duplex.serial,ray]
  congr 1
  omega

theorem index.order (b e : Bool) (i : Nat) : index b e i<index b e (i+1) := by
  have h := grows b e i
  unfold ray at h
  omega

theorem capture.read (s : State) (n w : Nat) (p : Probe) :
    recover p s.b s.e (capture s n p) w=residue (s.y+orient s.b n) w := by
  apply recover.exact
  intro i _
  simp only [capture,install,position,world.at,
    show 310*rank s+↑(310*n+p s.b s.e i:Nat)+ray s.b s.e i-310*rank s-
      ↑(310*n+p s.b s.e i:Nat)=ray s.b s.e i by omega,
    add,page.after,bit,sense,memory]
  rw [show rank s+↑n=orient s.b (s.y+orient s.b n) by
    cases s with
    | mk b e y => cases b <;> simp [rank,orient] <;>omega]

end Rule30.Rotor.Front.Pair.Compass.Duplex
