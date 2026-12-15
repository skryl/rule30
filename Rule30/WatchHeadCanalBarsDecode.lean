import Rule30.WatchHeadCanalBarsResult

/-! Decode every flag from an untimed first loss, using only its
date and the common dimensions. No search over flags or simulation
of any reference tape is needed by this arithmetic inverse. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch formula aligned bounded)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (breaks)
open Pivot (domain)
set_option maxRecDepth 4500

def measure (n b t : Nat) := (943*(3762*budget n b+523-t))/2^28
def correction (v : Nat) := (((v+1881*1198373)/8)*25249)%2^18
def recoverEpoch (v : Nat) := (v-2824*correction v)/1881
def unpack : Nat → Nat → Bits
  | 0,_ => []
  | k+1,r => r.testBit 22::unpack k (r/2^168)
def decode (n b t : Nat) :=
  let m := 2^(3*extent n b)
  unpack b (m-1-recoverEpoch (measure n b t)%m)

private theorem readBar (p : Bool) (w : Bits) :
    (digit (bar p++w)).testBit 22=p ∧ digit (bar p++w)/2^168=digit w := by
  have h := bounded (bar p)
  rw [sizeBar,show 3*56=168 from rfl] at h
  rw [concatenate,sizeBar,show 3*56=168 from rfl]
  constructor
  · have f := Nat.testBit_mod_two_pow (digit (bar p)+2^168*digit w) 168 22
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,decide_eq_true (by decide),Bool.true_and] at f
    rw [←f]
    cases p <;> decide +kernel
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h,Nat.zero_add]

theorem digits (xs w : Bits) : unpack xs.length (digit (input xs w))=xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [input,packed,List.append_assoc,List.length_cons,unpack,(readBar ..).1,(readBar ..).2]
    exact congrArg (List.cons p) ih

private theorem solve {u c v : Nat} (a : u+1198373=2^21*v) (l : c<10373) :
    correction (1881*u+2824*c)=c := by
  have e : (1881*u+2824*c+1881*1198373)/8=2^18*(1881*v)+353*c := by omega
  rw [correction,e,Nat.add_mul,Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left,
    show 353*c*25249=c+2^18*(34*c) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

private theorem reflect {m d u : Nat} (h : d<m) (a : m∣d+1+u) :
    m-1-u%m=d := by
  have k := Nat.mod_eq_zero_of_dvd a
  have t := Nat.mod_lt u (by omega : 0<m)
  rw [←Nat.add_mod_mod] at k
  by_cases e : d+1+u%m<m
  · rw [Nat.mod_eq_of_lt e] at k;omega
  have l : d+1+u%m-m<m := by omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt e),Nat.mod_eq_of_lt l] at k
  omega

private theorem linear {b k x y t : Nat}
    (s : (159:Int)+104*↑(9*k+1 : Nat)+7*↑k+1+↑(2^28*x+2^28*y : Nat)=264+943*↑(2*b : Nat))
    (a : 2^28*y+t=209*(9*k+1)+314) :
    (943*(3762*b+523-t))/2^28=1881*x+2824*y := by
  have h : 943*k+(2^28*x+2^28*y)=1886*b := by omega
  rw [show 943*(3762*b+523-t)=2^28*(1881*x+2824*y) by omega,Nat.mul_div_cancel_left _ (by decide)]

variable (n : Nat) (xs : Bits)

theorem measured : measure n xs.length (stamp n xs)=1881*epoch n xs+2824*adjust n xs := by
  have s := installedAt n xs
  have a := lossTime n xs
  rw [Cable.Duplex.point,Cable.Duplex.ray,Cable.Oscillator.coordinate,Cable.Duplex.T,
      point,prepared,contact,shift,Tide.period] at s
  rw [shift,Tide.period,Cable.Oscillator.delay,tempo,Cable.Duplex.T] at a
  exact linear s a

theorem alignedLabel : 2^(3*extent n xs.length)∣label n xs.length (highs xs) :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2
    (by have := addressBound n xs.length (highs xs);omega :
      3*extent n xs.length≤addressAt n xs.length (highs xs))) (aligned _ _)

theorem residue (p : Bool) : 2^21∣epoch n (p::xs)+1198373 := by
  have e := alignedLabel n (p::xs)
  have d : 2^21∣label n (p::xs).length (highs (p::xs)) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold extent size;omega :
      21≤3*extent n (p::xs).length)) e
  have t := arrival n (p::xs)
  rw [input,packed,List.append_assoc,formula,Nat.pow_zero,Nat.one_mul,
    show bar p=List.replicate 7 false++(bar p).drop 7 by cases p <;> rfl,
    List.append_assoc,concatenate,List.length_replicate,
    show digit (List.replicate 7 false)=1198372 by decide] at t
  rw [←t] at d
  omega

theorem inverse : decode n xs.length (stamp n xs)=xs := by
  cases xs with
  | nil => rfl
  | cons p xs =>
    obtain ⟨v,t⟩ := residue n xs p
    have a := solve t (smallAdjust n (p::xs))
    have k := measured n (p::xs)
    have e : recoverEpoch (measure n (p::xs).length (stamp n (p::xs)))=epoch n (p::xs) := by
      rw [recoverEpoch,k,a,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
    have h := bounded (input (p::xs) (intact n))
    rw [sizeInput n _ _ (.inl (.inl rfl))] at h
    have d := alignedLabel n (p::xs)
    rw [←arrival,formula,Nat.pow_zero,Nat.one_mul] at d
    dsimp only [decode]
    rw [e,reflect h d,digits]

theorem recoverBreak (w : Bits) (p : domain n w) (t : Nat)
    (h : breaks ((code xs.length).row (input xs w)) t) : decode n xs.length t=xs := by
  rw [installed n xs w p,exactBreak n xs w p] at h
  rw [h.1,inverse]

end Rule30.SparseTag.Square.Bars
