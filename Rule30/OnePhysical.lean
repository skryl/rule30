import Rule30.OneFrame

/-! The observer gets consecutive cell values and row delimiters.
It skips a fixed prelude and processes each successive pair with
the same one-counter program. The phase clock is finite. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open Plan (Target)

variable (p : Target)

def readPair (L : Film) (n : Nat) (s : State p) :=
  listen (active p n) (L (tick p n)) (L (tick p n+1)) s

def machine (L : Film) : Nat → State p
  | 0 => boot p
  | n+1 => readPair p L n (machine L n)

def alarm (L : Film) := ∃ n, (machine p L n).mode=.hit

variable (w : Word)

theorem measure (n : Nat) :
    let i := beginAt p w+n
    let v := cells (frame (row p w) (tick p n)) (-3) (4*i)
    (if active p n then runLength v else 0)=lamp p i := by
  dsimp only
  have h := clock_at p w n
  cases e : active p n with
  | false =>
    rw [e] at h
    simp only [lamp,if_neg (show ¬(beginAt p w+n)%unit p.prog=0 from
      fun l => by simp [active,l] at h),Bool.false_eq_true,↓reduceIte]
  | true =>
    rw [e] at h
    have f : (beginAt p w+n)%unit p.prog=0 := of_decide_eq_true h
    rw [if_pos rfl,strobe_at p w n e,lamp,if_pos f]
    let s := (beginAt p w+n)/unit p.prog
    have k : unit p.prog*s=beginAt p w+n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero f)
    have t : 0<s := by
      have := min_unit p.prog
      rw [first_time,Nat.mul_succ] at k
      exact Nat.pos_of_ne_zero fun a => by rw [a,Nat.mul_zero] at k;omega
    have z := (between p.prog s t).2
    rw [Caliper.width,show (Queue.panel p.prog).P=2*unit p.prog from two p.prog,Nat.mul_assoc 2,k] at z
    exact load _ _ _ (Caliper.high p.prog t) (by change gap p.prog s ≤ _;omega)

theorem pair (n : Nat) (s : State p) :
    readPair p (movie p w) n s=advance (beginAt p w+n) s := by
  rw [readPair,movie,movie,Ruler.add,show extent p w (tick p n+1)=extent p w (tick p n)+2 by
      unfold extent;omega,listen_eq,length_at,measure,advance,clock_at]

theorem matches_at (n : Nat) :
    machine p (movie p w) n=walk (beginAt p w) (boot p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [machine,pair,ih,walk]

theorem correct (L : Film) (h : Framed (row p w) L) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ alarm p L := by
  rw [unique h (framed p w),setup]
  unfold Accept alarm
  exact exists_congr fun n => by rw [matches_at,beginAt]

end Rule30.One
