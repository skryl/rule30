import Rule30.TrackForkStage

/-! In each lane the command depends only on the lane address, the
depth and the program bit. The data appear at one origin per slot. -/
namespace Rule30.TrackFork
open TrackBrake
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2500000

def gate (d i : Nat) := decide (i/2^(d+1)%2=1)
def enable (p : Bool) (r : Nat) := p && decide (r=3)
def point (d : Nat) := place (d+1)
def board (p : Bool) (d : Nat) (w : Word) (j : Int) : Bool :=
  let n := j.toNat/pitch (d+1)
  let i := n/12
  if 0≤j ∧ i<w.length then
    field d (depth (d+1) i) (raw (w[i]?.getD false) (n%12)) (enable p (n%12)) (gate d i)
      (↑(j.toNat%pitch (d+1))-↑(2*stop (d+1)+16))
  else false

theorem finite (p : Bool) (d : Nat) (w : Word) (j : Int)
    (e : j<0 ∨ ↑(pitch (d+1)*(12*w.length))≤j) : board p d w j=false := by
  have g : ¬(0≤j ∧ j.toNat/pitch (d+1)/12<w.length) := by
    rintro ⟨l,u⟩
    have v : j.toNat<pitch (d+1)*(12*w.length) := by
      rw [Nat.mul_comm,Nat.div_lt_iff_lt_mul (positive _) |>.symm]
      omega
    omega
  exact if_neg g

theorem inlet_bit (d h : Nat) (b e q : Bool) : field d h b e q 0=b := by
  by_cases m : d<h <;> simp [field,m,lane,seed]

theorem same (d h : Nat) (b a e q : Bool) (j : Int) (l : j≠0) :
    field d h b e q j=field d h a e q j := by
  by_cases m : d<h <;> simp [field,m,lane,seed,l]

theorem layout (p : Bool) (d : Nat) (v w : Word) (l : v.length=w.length) (j : Int) :
    let n := j.toNat/pitch (d+1)
    board p d v j≠board p d w j ↔
    0≤j ∧ n/12<w.length ∧ j.toNat%pitch (d+1)=2*stop (d+1)+16 ∧
    (n%12=2 ∨ n%12=3) ∧ v[n/12]?≠w[n/12]? := by
  simp only [board,l]
  by_cases e : 0≤j ∧ j.toNat/pitch (d+1)/12<w.length
  · rw [if_pos e,if_pos e,List.getElem?_eq_getElem (by omega : j.toNat/pitch (d+1)/12<v.length),
      List.getElem?_eq_getElem e.2]
    by_cases t : j.toNat%pitch (d+1)=2*stop (d+1)+16
    · rw [t,Int.sub_self,inlet_bit,inlet_bit]
      cases v[j.toNat/pitch (d+1)/12] <;> cases w[j.toNat/pitch (d+1)/12] <;>
        simp [raw,e] <;> omega
    rw [same _ _ _ (raw (w[j.toNat/pitch (d+1)/12]) (j.toNat/pitch (d+1)%12)) _ _ _
          (by omega)]
    simp [t]
  rw [if_neg e,if_neg e]
  simp only [ne_eq,not_true_eq_false,false_iff]
  intro g;exact e ⟨g.1,g.2.1⟩

variable {d i r : Nat} {p a : Bool} {w : Word}

theorem slot (v : w[i]?=some a) (u : r<12) :
    Covers (board p d w) (point d i r) d (depth (d+1) i) (raw a r) (enable p r) (gate d i) := by
  intro j m q
  have l : i<w.length := (List.getElem?_eq_some_iff.mp v).choose
  let k := (↑(2*stop (d+1)+16)+j).toNat
  have c : k<pitch (d+1) := by unfold pitch k;omega
  have n : (point d i r+j).toNat=pitch (d+1)*(12*i+r)+k := by unfold point place k;omega
  have g : 0≤point d i r+j := by unfold point place;omega
  rw [board]
  simp only [n,Nat.mul_add_div (positive _),Nat.div_eq_of_lt c,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt c,show (12*i+r)/12=i by omega,
    show (12*i+r)%12=r by omega,if_pos (And.intro g l),v,Option.getD_some,
    show (k:Int)-↑(2*stop (d+1)+16)=j by unfold k;omega]

theorem initial (v : w[i]?=some a) (u : r<12) :
    board p d w (point d i r)=raw a r := by
  have q := slot (d:=d) (p:=p) v u 0 (by omega) (by omega)
  simpa [inlet_bit] using q

theorem inlet (p : Bool) (d : Nat) (w : Word) :
    TrackBrake.inlet (board p d w) (d+1) w.length=DoubleRelay.Bobbin.Weave.input w := by
  apply direct
  intro i a v
  rw [input,show DoubleRelay.Bobbin.Weave.letter a=_ from (base a).1.symm]
  apply List.map_congr_left
  intro r u
  exact initial v (by simp only [List.mem_range] at u;omega)

end Rule30.TrackFork
