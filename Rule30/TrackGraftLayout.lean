import Rule30.TrackGraftPulse

/-! Five lanes per consecutive pair. The first two carry the
initial even letter and the third carries a surviving zero. The
fourth starts with a single bit and supplies the fresh pair. The
last supplies distinct padding cells. -/
namespace Rule30.TrackGraft
open TrackBrake (clock stop depth release)
set_option Elab.async false

abbrev Pair := Bool × Bool
abbrev Data := List Pair

def pitch (d : Nat) := 2*stop d+155
/-- Put the second zero lane of the last pair in the first
half-group at the extreme west, for the stationary detector. -/
def west (d : Nat) := 5*(2^(d-1)-1)+2
def order (d r : Nat) := if r=0 then west d else if r=west d then 0 else r
def place (d i r : Nat) : Int := ↑(pitch d*order d (5*i+r))+↑(2*stop d+16)
def span (d n : Nat) := pitch d*max (west d+1) (5*n)

theorem involution (d r : Nat) : order d (order d r)=r := by
  have l : 0<west d := by unfold west;omega
  unfold order
  by_cases a : r=0
  · simp [a,show west d≠0 by omega]
  by_cases b : r=west d <;> simp [a,b,show west d≠0 by omega]
def width (d i : Nat) := depth d (i+1)+1

def line (d i : Nat) (p : Pair) : Nat → Row
  | 0 => TrackBrake.lane (!p.1) (release 0)
  | 1 => TrackBrake.lane p.1 (release 0)
  | 2 => TrackBrake.lane (!p.2) (release (width d i))
  | 3 => TrackBrake.digit p.2.toNat
  | _ => TrackBrake.digit 0

def load (d : Nat) (w : Data) (j : Int) : Bool :=
  let n := order d (j.toNat/pitch d)
  let i := n/5
  if 0≤j ∧ i<w.length then
    line d i (w[i]?.getD (false,false)) (n%5) (↑(j.toNat%pitch d)-↑(2*stop d+16))
  else false

theorem positive (d : Nat) : 0<pitch d := by unfold pitch;omega

theorem finite (d : Nat) (w : Data) (j : Int) (e : j<0 ∨ ↑(span d w.length)≤j) :
    load d w j=false := by
  have g : ¬(0≤j ∧ order d (j.toNat/pitch d)/5<w.length) := by
    rintro ⟨l,u⟩
    have f : j.toNat<span d w.length := by
      rw [span,Nat.mul_comm,←Nat.div_lt_iff_lt_mul (positive d)]
      unfold order at u
      split at u <;> first | omega | (split at u <;> omega)
    omega
  exact if_neg g

variable {d i r : Nat} {w : Data} {p : Pair}

theorem cell (e : w[i]?=some p) (h : r<5) (j : Int) (l : -2*↑(stop d)-16≤j) (u : j<139) :
    load d w (place d i r+j)=line d i p r j := by
  have m : i<w.length := (List.getElem?_eq_some_iff.mp e).choose
  let q := (↑(2*stop d+16)+j).toNat
  have c : q<pitch d := by unfold pitch q;omega
  have n : (place d i r+j).toNat=pitch d*order d (5*i+r)+q := by unfold place q;omega
  have g : 0≤place d i r+j := by unfold place;omega
  rw [load]
  simp only [n,Nat.mul_add_div (positive d),Nat.div_eq_of_lt c,Nat.add_zero,involution,
    Nat.mul_add_mod,Nat.mod_eq_of_lt c,show (5*i+r)/5=i by omega,
    show (5*i+r)%5=r by omega,if_pos (And.intro g m),e,Option.getD_some,
    show (q:Int)-↑(2*stop d+16)=j by unfold q;omega]

theorem inlet (d : Nat) (e : w[i]?=some p) :
    let x := load d w
    (x (place d i 0),x (place d i 1),x (place d i 2),x (place d i 3))=
      (!p.1,p.1,!p.2,p.2) := by
  have h (r : Nat) (l : r<5) := cell (d:=d) e l 0 (by omega) (by decide)
  simp only [Int.add_zero] at h
  dsimp only
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem templates (d i r : Nat) (a b : Pair) (j : Int) (e : j≠0) :
    line d i a r j=line d i b r j := by
  match r with
  | 0 | 1 | 2 => simp [line,TrackBrake.lane,e]
  | 3 =>
    rcases a with ⟨x,y⟩
    rcases b with ⟨u,v⟩
    have h : 0≤j → (1:Nat).testBit j.toNat=false := by
      intro l;rw [show (1:Nat)=2^0 by decide,Nat.testBit_two_pow,decide_eq_false (by omega)]
    cases y <;> cases v <;> simp [line,TrackBrake.digit] <;> exact h
  | _+4 => rfl

theorem locations (d : Nat) (e : w[i]?=some p) :
    let x := load d w
    TrackBrake.Zone x (place d i 0) (stop d) (!p.1) 0 ∧
    TrackBrake.Zone x (place d i 1) (stop d) p.1 0 ∧
    TrackBrake.Zone x (place d i 2) (stop d) (!p.2) (width d i) ∧
    Window x (place d i 3) (stop d) p.2 ∧
    Window x (place d i 4) (stop d) false := by
  exact ⟨fun j l u => cell e (by decide : 0<5) j l (by omega),
    fun j l u => cell e (by decide : 1<5) j l (by omega),
    fun j l u => cell e (by decide : 2<5) j l (by omega),
    fun j l u => cell e (by decide : 3<5) j (by omega) u,
    fun j l u => cell e (by decide : 4<5) j (by omega) u⟩

end Rule30.TrackGraft
