import Rule30.QueueVetoCargoDates

/-! Preserve the entire moving strip carrying the payload.
A common polarity adjustment per payload flips only the
terminal tap or sites farther west. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

def anchor := lay (-1) 0 34

theorem top : Top anchor 0 34 := Queue.Tower.Sentry.Canal.upper _ _ _

theorem stable (q : Nat) : ∀ i≥(0:Int), frame anchor (32*q) i=anchor i := by
  induction q with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
  | succ q ih =>
    rw [Nat.mul_succ,Ruler.add]
    intro i l
    rw [Ruler.same ih _ _ l]
    exact top.returns (k:=0) (by decide +kernel) _ (by omega)

def ref : Clock where
  x := anchor
  d := 0
  P := 32
  E := 0
  B j := Copper.locate anchor 0 (-1) (32*2^j)
  H := stable 1
  L j := Copper.found (lower (-1) 0 34) (by decide)
    (by have := Generated.nonzero j;omega)

def pin (n : Nat) := ref.tap (rank n)
def station (n : Nat) := Copper.port (pin n) (date n)
def site (n : Nat) := station n-41*↑(date n+1)

variable (w : Word) (b : Bool)

theorem apart :
    finalAge w true=finalAge w false+2^rank w.length := by
  have d : body (payload w true)=body (payload w false)+2^(4*w.length)*8 := by
    rw [payload,payload,Queue.Binary.appended,Queue.Binary.appended,packed,
      show body (token true)=23 from rfl,show body (token false)=15 from rfl,
      show 23=15+8 by decide,Nat.mul_add,Nat.add_assoc]
  rw [finalAge,finalAge,age,age,d,rank,Nat.pow_add,size,Nat.pow_add,
    ←Nat.mul_add]
  congr 1
  rw [Nat.mul_add,Nat.add_right_comm]
  omega

def lift := if ref.row (finalAge w false) (pin w.length) then 2^rank w.length else 0
def target := finalAge w b+lift w
def preload := target w b+2^(rank w.length+1)*scale w.length-scale w.length
def initial := ref.row (preload w b)
def bare := Copper.plug (initial w b) (pin w.length) (date w.length)

theorem normalized : ref.row (target w b) (pin w.length)=b := by
  have h : ref.row (target w false) (pin w.length)=false := by
    rw [target,lift]
    split
    · rename_i e
      rw [pin,Bool.eq_not_of_ne (ref.front _ _).1]
      rw [pin] at e
      rw [e];rfl
    rename_i e
    rw [Nat.add_zero]
    exact Bool.eq_false_iff.mpr e
  cases b
  · exact h
  rw [target,apart,Nat.add_right_comm,←target,pin,Bool.eq_not_of_ne (ref.front _ _).1]
  rw [pin] at h
  rw [h];rfl

theorem retain (t : Nat) (i : Int) (l : pin w.length≤i) :
    frame (bare w b) t i=frame (initial w b) t i :=
  Ruler.same (Copper.upper _ _ _ _) _ _ l

theorem capture (i : Int) (l : pin w.length≤i) :
    frame (initial w b) (date w.length) i=ref.row (target w b) i := by
  have a : scale w.length≤2^(rank w.length+1)*scale w.length :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have u : preload w b+scale w.length=target w b+2^(rank w.length+1)*scale w.length :=
    Nat.sub_add_cancel (by omega)
  rw [initial,show date w.length=ref.P*scale w.length from rfl,←ref.add,u]
  exact ref.periodic _ _ _ _ (Int.lt_of_lt_of_le (ref.decrease _) l)

theorem carried (i : Int) (l : pin w.length<i) :
    frame (bare w b) (date w.length) i=ref.row (finalAge w b) i := by
  rw [retain _ _ _ _ (by omega),capture _ _ _ (by omega),target,lift]
  split
  · exact (ref.front _ _).2 i l
  rw [Nat.add_zero]

theorem signal :
    Coupler.Panel (run (bare w b) (date w.length)) (station w.length) ∧
    run (bare w b) (date w.length) (station w.length+31)=b := by
  obtain ⟨a,e⟩ := Copper.fit (initial w b) (pin w.length) (date w.length)
  exact ⟨a,e.trans ((capture w b _ (Int.le_refl _)).trans (normalized w b))⟩

end Rule30.QueueVeto.Cargo
