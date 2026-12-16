import Rule30.CopperFlagAnchor

/-! The reference sits east of an ordinary phase-four Canal sender.
Choosing the displacement modulo 128 preserves the literal program. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
def plate (k : Nat) (b : Bool) : Row := fun i =>
  if i<31 then Coupler.install 0 true i else if i=31 then b else run (medium k) (lag k) i

variable (k : Nat) (b : Bool)

theorem panel : Coupler.Panel (plate k b) 0 := by
  apply (Coupler.panel 0 true).free
  intro i l
  rw [plate,if_pos (by omega)]

theorem contact : plate k b 31=b := by rw [plate,if_neg (by decide),if_pos rfl]

theorem same (i : Int) (h : i≠31) : plate k b i=plate k true i := by
  rw [plate,plate,if_neg h,if_neg h]

theorem upper (i : Int) (h : 31<i) :
    plate k b i=run (medium k) (lag k) i := by
  rw [plate,if_neg (by omega),if_neg (by omega)]

theorem stopped (i : Int) (h : 29-↑(offset k)+↑(lag k)<i) : plate k b i=false := by
  have u := priorCrown k
  have v := number k
  rw [upper _ _ _ (by omega),medium,evolve]
  exact ends _ _ (by omega)

theorem goes : trace (plate k false) 0 4 72 ∧
    Queue.Tower.Sentry.Canal.Pulse (run (plate k false) 72) 0 :=
  (panel _ _).fire (contact _ _)

theorem stays : Off (plate k true) 0 := ((panel _ _).block (contact _ _)).1

theorem cap : lag k≤128*2^rank k*2^700 := by
  have l : distance k≤Copper.locate anchor 12 0 (128*2^rank k) := (Odometer.first_spec ..).1
  have u : Copper.locate anchor 12 0 (128*2^rank k)≤
      ((12:Int)-Copper.bottom 0 (128*2^rank k)).toNat := (Odometer.first_spec ..).1
  have h := Nat.two_pow_pos (rank k)
  have v := offsetRange k
  have e : 4096≤2^700 := Nat.pow_le_pow_right (show 0<(2:Nat) by decide)
    (show 12≤700 by decide)
  have r := Nat.mul_le_mul_left (128*2^rank k) e
  unfold lag
  unfold Copper.bottom at u
  omega

variable (q : Setup)
def span := 128*2^rank q.k*2^700*q.w
def entry := span q-lag q.k
def pin : Int := 31-↑(span q)
def west : Int := 0-41*↑(span q)
def roof : Int := 29-↑(offset q.k)-↑(entry q)
def header : Int := 12-↑(offset q.k)-↑(entry q)

theorem sum : entry q+lag q.k=span q := by
  have l := cap q.k
  have v := Nat.mul_le_mul_left (128*2^rank q.k*2^700) q.positive
  rw [Nat.mul_one] at v
  exact Nat.sub_add_cancel (Nat.le_trans l v)

theorem position : pos q.k=pin q+↑(entry q) := by
  have := number q.k
  rw [pin,←sum];omega

theorem strict : pin q<header q ∧ header q<roof q := by
  have h := priorCrown q.k
  rw [position] at h
  unfold header roof
  omega

end Rule30.Copper.Flag
