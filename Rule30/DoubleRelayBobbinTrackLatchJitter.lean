import Rule30.DoubleRelayBobbinTrackLatchCache

/-! One integer represents a coarse reference date together with
its resolution. Replacing the reference by a coarser one requires
no access to the original date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def pack (d t : Nat) := 2^d*(2*(t/2^d)+1)
def unit (s : Nat) := 2^(Missing.valuation s)
def reference (s : Nat) := (s-unit s)/2
def measure (s t : Nat) :=
  let q := unit s
  (8*q)*((t+4*q-reference s)/(8*q))

theorem unpack (d t : Nat) : unit (pack d t)=2^d := by
  rw [unit,pack,Missing.odd _ _ (by omega)]

theorem base (d t : Nat) : reference (pack d t)=2^d*(t/2^d) := by
  rw [reference,unpack,pack,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel,
      Nat.mul_left_comm _ 2,Nat.mul_div_cancel_left _ (by decide)]

theorem coarser {d r : Nat} (h : d≤r) (t : Nat) :
    pack r (reference (pack d t))=pack r t := by
  obtain ⟨m,e⟩ := Nat.pow_dvd_pow 2 h
  rw [base,pack,pack,e,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.div_div_eq_div_mul]

theorem bounds (d t : Nat) : reference (pack d t)≤t ∧ t<reference (pack d t)+2^d := by
  rw [base]
  have := Nat.mod_add_div t (2^d)
  have := Nat.mod_lt t (Nat.two_pow_pos d)
  omega

def Close (d x y : Nat) := x≤y+2^d ∧ y≤x+2^d

theorem weaken {d r x y : Nat} (h : Close d x y) (l : d≤r) : Close r x y := by
  have := Nat.pow_le_pow_right (by decide : 0<2) l
  unfold Close at *
  omega

theorem round {d x y u v : Nat} (a : Close d x u) (b : Close d y v) (l : x≤y)
    (g : 2^(d+3)∣y-x) : measure (pack d u) v=y-x := by
  have r := bounds d u
  rw [measure,unpack]
  unfold Close at a b
  obtain ⟨m,e⟩ := g
  rw [Nat.pow_add,Nat.mul_comm (2^d),show 2^3=8 by decide] at e
  have k : (v+4*2^d-reference (pack d u))/(8*2^d)=m := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm m];omega
    rw [Nat.succ_mul m,Nat.mul_comm m]
    have := Nat.two_pow_pos d
    omega
  rw [k,e]

theorem minimum (P : Word) : 284≤Missing.rank (table P) := by
  have g := Queue.enough (table P) (0:Fin 8)
  have c : 34≤(Queue.signals ((table P).rules (0:Fin 8))).log2 := by
    change 34≤(Queue.signals [false,false,true,false,false,false,false,false,false,false,false,false]).log2
    exact (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h := Nat.lt_of_le_of_lt c g
  rw [Missing.rank,Queue.length,show (table P).size=8 by rfl]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter
