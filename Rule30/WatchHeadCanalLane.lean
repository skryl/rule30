import Rule30.WatchHeadCanalLaneGate
import Rule30.WatchHeadCanalDockSeedRun

/-! A 36-site carrier with right-moving period 18. In the ordinary
frame it has a diagonal of zeros travelling west at speed one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.hop Ray.hop_bit)

def band (t : Nat) := match t%3 with
  | 0 => 0x65716a7a3
  | 1 => 0x7a365716a
  | _ => 0x16a7a3657

def rail (t i : Nat) := (band t).testBit ((i+2*t)%36)

theorem railEq {t i r j : Nat} (p : t%18=r%18) (h : i%36=j%36) : rail t i=rail r j := by
  rw [rail,rail,show (i+2*t)%36=(j+2*r)%36 by omega]
  unfold band
  rw [show t%3=r%3 by omega]

private theorem ring : ∀ t : Fin 18, ∀ i : Fin 36,
    localRule (rail t.val i.val) (rail t.val (i.val+1)) (rail t.val (i.val+2))=
      rail (t.val+1) i.val := by decide +kernel

theorem roll (t i : Nat) :
    localRule (rail t i) (rail t (i+1)) (rail t (i+2))=rail (t+1) i := by
  have p := ring ⟨t%18,by omega⟩ ⟨i%36,by omega⟩
  simp only [rail,band,show t%18%3=t%3 by omega,
    show (t%18+1)%3=(t+1)%3 by omega,
    show (i%36+2*(t%18))%36=(i+2*t)%36 by omega,
    show (i%36+1+2*(t%18))%36=(i+1+2*t)%36 by omega,
    show (i%36+2+2*(t%18))%36=(i+2+2*t)%36 by omega,
    show (i%36+2*(t%18+1))%36=(i+2*(t+1))%36 by omega] at p
  exact p

def body (t z i : Nat) := if i<21 then z.testBit i else rail t i

def High (x : Row) (a : Int) (t z : Nat) := ∀ i : Nat, x (a+↑i)=body t z i

def roof (t : Nat) := (rail t 21).toNat+2*(rail t 22).toNat
def seed : Nat := 0xedf3e
def extend (t z : Nat) := 2^21*roof t+z%2^21
def hop (t z : Nat) := Ray.hop (extend t z)%2^21
def walk (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => hop t (walk z t)

theorem inside (t z i : Nat) (l : i<23) : (extend t z).testBit i=body t z i := by
  rw [extend,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),body]
  split
  · rename_i p
    rw [Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]
  rcases (show i=21 ∨ i=22 by omega) with h|h <;>
    rw [h,roof] <;> cases rail t 21 <;> cases rail t 22 <;> decide

theorem update (t z i : Nat) :
    body (t+1) (hop t z) i=localRule (body t z i) (body t z (i+1)) (body t z (i+2)) := by
  by_cases p : i<21
  · rw [←inside t z i (by omega),←inside t z (i+1) (by omega),←inside t z (i+2) (by omega),
      body,if_pos p,hop,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and,Ray.hop_bit]
  simp only [body,if_neg p,if_neg (by omega : ¬i+1<21),if_neg (by omega : ¬i+2<21),roll]

variable {x : Row} {a : Int} {z t : Nat}

theorem High.step (p : High x a t z) : High (Rule30.step x) (a+1) (t+1) (hop t z) := by
  intro i
  rw [Rule30.step,show a+1+↑i-1=a+↑i by omega,show a+1+↑i+1=a+↑(i+2:Nat) by omega,
    show a+1+↑i=a+↑(i+1:Nat) by omega,p,p,p,update]

theorem High.run (p : High x a 0 z) (u : Nat) :
    High (Rule30.run x u) (a+↑u) u (walk z u) := by
  induction u with
  | zero => simpa only [Int.natCast_zero,Int.add_zero,Rule30.run,walk] using p
  | succ u ih =>
    rw [Rule30.run,walk,show a+↑(u+1:Nat)=a+↑u+1 by omega]
    exact ih.step

theorem High.frame (p : High x a 0 z) (u : Nat) :
    High (Ruler.frame x u) a u (walk z u) := by
  intro i
  rw [Ruler.frame,show a+↑i+↑u=a+↑u+↑i by omega,p.run]

theorem High.reset (p : High x a t z) (l : t%18=0) : High x a 0 z := by
  intro i
  rw [p,body,body,railEq (t:=t) (r:=0) (i:=i) (j:=i) l rfl]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
