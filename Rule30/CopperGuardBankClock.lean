import Rule30.CopperGuardBankLive

/-!
One header, one period and one common phase adjustment for every
entry of the truth table. A high-to-low sweep sets the polarity
of every potential head within the table. The adjustment never
takes an address or an initial tape as an argument.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Queue.Binary (age body)
open Pulse (Word)
open Ruler (frame)

def span (t : Word) := (Queue.Fast.raw (program t)).length
def halves (t : Word) := (span t+1)/2
def power (t : Word) := (halves t).log2+1+halves t
def period (t : Word) := 2^power t
def base (t : Word) : Row := fun i =>
  if i<0 then Canal.ground 4 (-1-i).toNat else
    ((Queue.Fast.raw (program t))[i.toNat]?).getD false

theorem north (t : Word) (i : Int) (h : ↑(span t)≤i) : base t i=false := by
  rw [base,if_neg (by omega),List.getElem?_eq_none (by unfold span at h;omega)]
  rfl

theorem south (t : Word) : Canal.Lower (base t) (-1) 4 := by
  intro i
  rw [base,if_pos (by omega),show ((-1:Int)-(-1-↑i)).toNat=i by omega]

theorem returns (t : Word) : ∀ i≥0, frame (base t) (period t) i=base t i := by
  intro i a
  have h := RayPeriod.blank (north t) (halves t) _ Nat.lt_log2_self 0 i
    (by unfold halves;omega)
  rw [Ruler.origin,Nat.zero_add] at h
  exact h

theorem dyad (t : Word) (j : Nat) : period t*2^j%13≠0 := by
  have g (i : Nat) : 2^i%13≠0 := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ];omega
  rw [period,←Nat.pow_add]
  exact g _

def clock (t : Word) : Clock where
  x := base t
  d := 0
  P := period t
  E := 0
  B j := Copper.locate (base t) 0 (-1) (period t*2^j)
  H := returns t
  L j := Copper.found (south t) (by decide) (dyad t j)

def adjust (c : Clock) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let a := adjust c k
    if c.row (a+2^k) (c.tap (k+1)) then a else a+2^(k+1)

theorem adjusted (c : Clock) (m k : Nat) (h : k<m) :
    c.row (adjust c m+2^k) (c.tap (k+1))=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [adjust]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · split
      · assumption
      rename_i g
      rw [Nat.add_right_comm,Bool.eq_not_of_ne (c.front _ _).1,Bool.eq_false_iff.mpr g]
      rfl
    split
    · exact ih l
    rw [Nat.add_right_comm,(c.front _ _).2 _ (c.decreasing (Nat.succ_lt_succ l)),ih l]

def bias (t : Word) := adjust (clock t) (finish t)
def original (t w : Word) := (clock t).row (bias t+age 0 w)
def ray (t : Word) (k : Nat) := (clock t).tap (k+1)
def tick (t : Word) := period t*delay t

theorem polarity (t : Word) (k : Nat) (h : k<finish t) (b : Bool) (w : Word) :
    (clock t).row (bias t+age k (b::w)) (ray t k)=b := by
  rw [GuardMarch.phase,←Nat.add_assoc,ray,(clock t).stride,bias,adjusted _ _ _ h]
  cases b <;> simp [Bool.toNat] <;> omega

theorem launch {t x y : Word} {b : Bool} (e : t=x++b::y) :
    age 0 (input x)+delay t=age (index x) (output b y) := by
  rw [e,balance]

theorem bit {t x y : Word} {b : Bool} (e : t=x++b::y) :
    frame (original t (input x)) (tick t) (ray t (index x))=b := by
  change frame ((clock t).row (bias t+age 0 (input x))) ((clock t).P*delay t) _=_
  rw [←(clock t).add,Nat.add_assoc,launch e]
  exact polarity t _ (ahead e) b _

end Rule30.Copper.GuardBank
