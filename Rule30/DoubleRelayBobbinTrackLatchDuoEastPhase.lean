import Rule30.DoubleRelayBobbinTrackLatchDuoEastOrder

/-! Every interval of 143 consecutive retry indices realizes every
Flare phase exactly once. The same holds for a stationary grid. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev Slot := Fin 143

def solve : Nat → Int → Slot
  | 0, x => ⟨((46*x)%143).toNat, by omega⟩
  | n+1, x => solve n ((72*x)%143)

theorem solves (n : Nat) (x : Int) (s : Slot) :
    (28*(2:Int)^n*s.val)%143=x%143 ↔ s=solve n x := by
  induction n generalizing x with
  | zero =>
    rw [solve,Int.pow_zero,Int.mul_one,Fin.ext_iff]
    dsimp only
    omega
  | succ n ih =>
    rw [solve,←ih,Int.pow_succ,←Int.mul_assoc,Int.mul_right_comm _ 2]
    omega

variable (P v : Word)

def flare (i k : Nat) : Int := (38+site P v i k+39*↑(date P v i k))%143
def exponent (i : Nat) := (tape v).length+1+(384*P.length+476)+3*i
def grid (i N : Nat) (x : Int) := solve (exponent P v i) (x-site P v i N)
def aligned (i N : Nat) (x : Int) := grid P v i N (-25*(x-38-39*↑(offset P v i)))

variable {P}
theorem power (t : Tuned P) (i : Nat) : stepSize P v i=2^exponent P v i := by
  rw [stepSize,period t,←Nat.pow_add];rfl

theorem fixed (t : Tuned P) (i N : Nat) (x : Int) (s : Slot) :
    site P v i (N+s.val)%143=x%143 ↔ s=grid P v i N x := by
  rw [grid,←solves,site,site,date,date,delay,delay,Nat.mul_add,power v t]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    show ((28:Nat):Int)=28 from rfl,show ((2:Nat):Int)=2 from rfl]
  omega

theorem allPhases (t : Tuned P) (i N : Nat) (x : Int) (s : Slot) :
    flare P v i (N+s.val)=x%143 ↔ s=aligned P v i N x := by
  rw [aligned,←fixed v t,flare,site,tap]
  omega

theorem unique (t : Tuned P) (i N : Nat) (x : Int) :
    ∃s : Slot,∀r : Slot,flare P v i (N+r.val)=x%143 ↔ r=s :=
  ⟨aligned P v i N x,allPhases v t i N x⟩

/-- Select K separate copies with prescribed Flare phases.
Their indices all belong to a common interval [143K,286K). -/
def choose (P v : Word) (i : Nat) {K : Nat} (j : Fin K) (x : Int) :=
  143*K+143*j.val+(aligned P v i (143*K+143*j.val) x).val

variable {v} {K i l : Nat}

theorem phase (t : Tuned P) (v : Word) (i : Nat) (j : Fin K) (x : Int) :
    flare P v i (choose P v i j x)=x%143 :=
  (allPhases v t _ _ _ _).mpr rfl

theorem span (P v : Word) (i : Nat) (j : Fin K) (x : Int) :
    0<choose P v i j x ∧ 143*K≤choose P v i j x ∧ choose P v i j x<286*K := by
  unfold choose;omega

theorem local_order (P v : Word) (i : Nat) {j m : Fin K} (h : j<m) (x y : Int) :
    site P v i (choose P v i j x)<site P v i (choose P v i m y) ∧
    date P v i (choose P v i j x)<date P v i (choose P v i m y) := by
  apply within
  unfold choose;omega

theorem fresh {H : Prop} (h : Emitter P v H) (a : i<l) (j m : Fin K) (x y : Int) :
    (date P v i (choose P v i j x):Int)<site P v l (choose P v l m y) := by
  obtain ⟨u,_,b⟩ := span P v i j x
  have := span P v l m y
  exact separation h a u (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
