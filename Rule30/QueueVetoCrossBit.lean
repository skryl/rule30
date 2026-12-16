import Rule30.QueueVetoCrossRanks

/-! All continuations of the reference command at a fixed rank
share the same eastern half-line above the head pin. Their head bits
differ there at every common delay, independently of the survivor. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open Queue.Binary (bits)

private theorem stride (c : Clock) (n j k t : Nat) :
    frame (c.row (n+2^j*k)) t (c.tap j)=
      (frame (c.row n) t (c.tap j) ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Bool.eq_not_of_ne (Ruler.front (c.front _ j) _).1,ih]
    by_cases a : k%2=1
    · simp [a,show (k+1)%2≠1 by omega]
    simp [a,show (k+1)%2=1 by omega]

private theorem counted (j : Nat) (u : Word) :
    age j u=2^j*5+2^(j+1)*body u := by
  rw [age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
  congr 1;omega

def trial (j : Nat) (u : Word) := b.baseClock.row (age j u)
def bias (j s : Nat) := !(frame (b.baseClock.row (2^j*5)) s (b.baseClock.tap (j+1)))

theorem trialHead (j : Nat) (u : Word) (s : Nat) :
    frame (b.trial j u) s (b.baseClock.tap (j+1))=(b.bias j s ^^ u.headD true) := by
  rw [trial,counted,stride]
  have q : decide (body u%2=1)=(!u.headD true) := by
    cases u with
    | nil => rfl
    | cons a u => cases a <;> simp [body,Nat.add_mod,Nat.mul_mod]
  rw [q,bias]
  cases u.headD true <;> simp

theorem trialEast (j : Nat) (u v : Word) (s : Nat) (i : Int) (l : b.baseClock.tap (j+1)<i) :
    frame (b.trial j u) s i=frame (b.trial j v) s i := by
  apply Ruler.same (a:=i) _ _ _ (Int.le_refl _)
  intro d h
  rw [trial,trial,counted,counted,b.baseClock.periodic _ _ _ d (Int.lt_of_lt_of_le l h),
    b.baseClock.periodic _ _ _ d (Int.lt_of_lt_of_le l h)]

theorem trialRank (j k : Nat) (h : j<k) (u v : Word) (s : Nat) :
    frame (b.trial j u) s (b.baseClock.tap j)≠frame (b.trial k v) s (b.baseClock.tap j) := by
  obtain ⟨n,e⟩ := Nat.pow_dvd_pow 2 (show j+1≤k from h)
  have a : age j u=0+2^j*(2*body u+5) := (Nat.zero_add _).symm
  have f : age k v=0+2^j*(2*(n*(2*body v+5))) := by
    rw [age,e,Nat.pow_succ,Nat.zero_add,Nat.mul_assoc,Nat.mul_assoc]
  rw [trial,trial,a,f,stride,stride,
    decide_eq_true (show (2*body u+5)%2=1 by omega),
    decide_eq_false (show (2*(n*(2*body v+5)))%2≠1 by omega)]
  simp

theorem trialParse (w : Word) (m : Nat) (j : Nat) (u : Word) :
    parse (b.clock w) m (b.trial j u) j u=true := by
  let n := age j u
  let r := bits (b.clock w) m j u
  let h := (b.clock w).offset n r
  apply ((b.clock w).band (b.trial j u) ((b.clock w).row h) r).mpr
  intro i l _
  rw [tap_eq] at l
  have z : epoch w+h=n+2^r*((b.clock w).E+1) := (b.clock w).offset_age _ _
  rw [row_eq,z,b.baseClock.periodic _ _ _ _ l];rfl

theorem trialHeader (w : Word) (j : Nat) (u : Word) (i : Int) (l : i>(b.clock w).d) :
    b.trial j u i=(b.clock w).x i := by
  exact (b.baseClock.fixed _ _ (Int.le_of_lt l)).trans
    (b.baseClock.fixed _ _ (Int.le_of_lt l)).symm

end Board
end Rule30.QueueVeto.Compare
