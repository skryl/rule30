import Rule30.CompassBellCrestStationMount
import Rule30.WatchHeadSentryProof

/-!
The finite Sentry checker can also certify rows with arbitrary right
exteriors. The first 13 bits at the end of the checked gap suffice for
a proof of permanent silence. For any proposed later alarm, truncate
far enough to cover that alarm and apply the finite stability theorem.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Queue.Tower (waiting trial)
open Queue.Tower.Sentry (outcome finish chain)

open Watched.Control (Gap Stable First build after)
open Queue.Tower

def Same (x y : Row) (n : Nat) := ∀ i : Int, i≤↑n → x i=y i

variable {x y z : Row} {n m k : Nat}

theorem Same.advance (h : Same x y k) (e : n+m≤k) :
    Same (run x m) (run y m) n := by
  intro i a
  apply light_cone
  intro j _ l
  exact h j (by omega)

theorem Same.alarm (h : Same x y n) (e : 1≤n) :
    Watched.alarm.fires x ↔ Watched.alarm.fires y := by
  rw [Watched.alarm_iff,Watched.alarm_iff,h 0 (by omega),h 1 (by omega)]

theorem Same.gap (h : Same x y k) (g : Gap y m z) (e : m<k) :
    Gap x m (run x m) := by
  refine ⟨rfl,?_⟩
  intro j l
  exact mt ((h.advance (n:=1) (m:=j) (by omega)).alarm (by decide)).mp (g.silent j l)

theorem Same.flip (h : Same x y k) (i : Int) :
    Same (Sentry.flip x i) (Sentry.flip y i) k := by
  intro j e
  rw [Sentry.flip,Sentry.flip,trial,trial]
  split
  · subst j;rw [h i e]
  exact h j e

def take (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => 2^1*take (fun i => x (i+1)) n+(x 1).toNat

theorem bit (x : Row) (n i : Nat) (l : i<n) : (take x n).testBit i=x (1+↑i) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [take,Nat.testBit_two_pow_mul_add _ (Bool.toNat_lt _)]
    split
    · rw [show i=0 by omega,show 1+↑(0:Nat)=(1:Int) by rfl]
      cases x 1 <;> rfl
    rw [ih _ _ (by omega)]
    exact congrArg x (by omega)

theorem Same.stable {w : Nat} (h : Same x (waiting w) 13) (s : Stable w) :
    ¬Watched.alarm.eventually x := by
  rintro ⟨t,f⟩
  let u := take x (t+13)
  have b : Same x (waiting u) (t+13) := by
    intro i a
    by_cases l : i≤0
    · rw [h i (by omega)]
      change build (Watched.Control.ground 0) w i=build (Watched.Control.ground 0) u i
      rw [build,build,if_pos l,if_pos l]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
    change x _=build (Watched.Control.ground 0) u _
    rw [Watched.Control.right]
    exact (bit _ _ _ (by omega)).symm
  have p : Watched.Match u w 13 := by
    intro i l
    have v := (b (1+↑i) (by omega)).symm.trans (h (1+↑i) (by omega))
    change build (Watched.Control.ground 0) u _=build (Watched.Control.ground 0) w _ at v
    rwa [Watched.Control.right,Watched.Control.right] at v
  have a : Stable u := by rw [Stable,p.clip];exact s
  exact a.silent ⟨t,((b.advance (n:=1) (m:=t) (by omega)).alarm (by decide)).mp f⟩

theorem Same.checked {b : Bool} {u : Nat}
    (h : Same x (waiting u) k) (e : 10*n+13≤k) (f : finish b n u=true) :
    outcome x b (10*n) := by
  rw [finish,Bool.and_eq_true] at f
  have g := Watched.Control.allowed n u f.1
  have a := h.gap g (by omega)
  have p := h.advance (n:=13) (m:=10*n) (by omega)
  rw [g.eq] at p
  cases b
  · exact mt a.eventual.mp (p.stable (by unfold Stable;exact of_decide_eq_true f.2))
  exact a.report ((p.alarm (by decide)).mpr ((Watched.Control.gate [] _).mpr f.2))

def tile : Nat → Nat
  | 0 => 0
  | n+1 => 2^143*tile n+stripe

theorem stripeAt (i n : Nat) (e : i<143*n) :
    (tile n).testBit i=stripe.testBit (i%143) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (by decide)]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
    rw [ih (i-143) (by omega),show (i-143)%143=i%143 by omega]

def image (b : Bool) := 2^58*tile 28+payload b

theorem covered (b : Bool) : Same (line b) (waiting (image b)) 4062 := by
  intro i a
  change line b i=build (Watched.Control.ground 0) (image b) _
  rw [line,build]
  split;· rfl
  rw [image,Nat.testBit_two_pow_mul_add _ (by cases b <;> decide)]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),stripeAt _ _ (by omega),
    show (i-1).toNat-58=(i-59).toNat by omega]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
