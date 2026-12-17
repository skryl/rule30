import Rule30.TrackBrakeCausal
import Rule30.TrackKilnSource

/-! A row of independent lanes. Slot i first becomes blank after its
last round as an even-stride survivor. Every sublane in the slot has
the same collision time. The input changes two sites per changed letter. -/
namespace Rule30.TrackBrake
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def depth : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,i => if i%2=0 then depth d (i/2)+1 else 0

theorem layer (d k i : Nat) (h : k≤d) :
    k≤depth d i ↔ ∃j,i=2^k*j := by
  induction d generalizing i k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [depth,Nat.pow_succ',show (∃j,i=2*2^k*j)=(∃j,i=2*(2^k*j)) by
        simp only [Nat.mul_assoc]]
      by_cases e : i%2=0
      · rw [if_pos e,Nat.succ_le_succ_iff,ih k (i/2) (by omega)]
        constructor
        · rintro ⟨j,hj⟩;exact ⟨j,by omega⟩
        rintro ⟨j,hj⟩;exact ⟨j,by omega⟩
      rw [if_neg e]
      constructor
      · omega
      rintro ⟨j,hj⟩;omega

def stop (d : Nat) := clock (2*d+2)
def pitch (d : Nat) := 2*stop d+56
def place (d i r : Nat) : Int := ↑(pitch d*(12*i+r))+↑(2*stop d+16)
def raw (a : Bool) (r : Nat) := decide (r=2+a.toNat)

def load (d : Nat) (w : Word) (j : Int) : Bool :=
  let n := j.toNat/pitch d
  let i := n/12
  if 0≤j ∧ i<w.length then
    lane (raw (w[i]?.getD false) (n%12)) (release (depth (d+1) i))
      (↑(j.toNat%pitch d)-↑(2*stop d+16))
  else false

theorem positive (d : Nat) : 0<pitch d := by unfold pitch;omega

theorem finite (d : Nat) (w : Word) (j : Int)
    (e : j<0 ∨ ↑(pitch d*(12*w.length))≤j) : load d w j=false := by
  have g : ¬(0≤j ∧ j.toNat/pitch d/12<w.length) := by
    rintro ⟨l,u⟩
    have v : j.toNat<pitch d*(12*w.length) := by
      rw [Nat.mul_comm,Nat.div_lt_iff_lt_mul (positive d) |>.symm]
      omega
    omega
  exact if_neg g

variable {d i r : Nat} {w : Word} {a : Bool}

theorem slot (e : w[i]?=some a) (u : r<12) :
    Zone (load d w) (place d i r) (stop d) (raw a r) (depth (d+1) i) := by
  intro j m q
  have l : i<w.length := (List.getElem?_eq_some_iff.mp e).choose
  let p := (↑(2*stop d+16)+j).toNat
  have c : p<pitch d := by unfold pitch p;omega
  have n : (place d i r+j).toNat=pitch d*(12*i+r)+p := by unfold place p;omega
  have g : 0≤place d i r+j := by unfold place;omega
  rw [load]
  simp only [n,Nat.mul_add_div (positive d),Nat.div_eq_of_lt c,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt c,show (12*i+r)/12=i by omega,
    show (12*i+r)%12=r by omega,if_pos (And.intro g l),e,Option.getD_some,
    show (p:Int)-↑(2*stop d+16)=j by unfold p;omega]

theorem initial (e : w[i]?=some a) (u : r<12) :
    load d w (place d i r)=raw a r := by
  have q := slot (d:=d) e u 0 (by omega) (by omega)
  simpa [lane] using q

theorem layout (d : Nat) (v w : Word) (l : v.length=w.length) (j : Int) :
    let n := j.toNat/pitch d
    load d v j ≠ load d w j ↔
    0≤j ∧ n/12<w.length ∧ j.toNat%pitch d=2*stop d+16 ∧
    (n%12=2 ∨ n%12=3) ∧ v[n/12]?≠w[n/12]? := by
  simp only [load,l]
  by_cases e : 0≤j ∧ j.toNat/pitch d/12<w.length
  · rw [if_pos e,if_pos e,List.getElem?_eq_getElem (by omega : j.toNat/pitch d/12<v.length),
      List.getElem?_eq_getElem e.2,lane,lane]
    by_cases t : j.toNat%pitch d=2*stop d+16
    · rw [t]
      cases v[j.toNat/pitch d/12] <;> cases w[j.toNat/pitch d/12] <;>
        simp [raw,e] <;> omega
    by_cases f : j.toNat%pitch d<2*stop d+16
    · rw [if_pos (by omega),if_pos (by omega)]
      simp [t]
    rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]
    simp [t]
  rw [if_neg e,if_neg e]
  simp only [ne_eq,not_true_eq_false,false_iff]
  intro g;exact e ⟨g.1,g.2.1⟩

end Rule30.TrackBrake
