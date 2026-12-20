import Rule30.TrackSpoolSpindleAxleDialMeterStamp

/-!
A first local event on the raw moving diagonal. Its observer uses no
count, elapsed-time estimate, source value or target label. The
opening word itself distinguishes both inputs to the final addition.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Bank (Boot)
open Packet (Has)
set_option maxHeartbeats 1350000
set_option maxRecDepth 6100

variable {x v : Row} {j : Int} {z : Fin 4} {T L k a t : Nat} {b : Bool}

theorem event (h : Input x j t b) (e : Agree v x (j-24)) (u : Head v j (digit a)) :
    First v j (t+27) (digit (a+t/12)) b := by
  have l : 12*(t/12)=t := by have := h.1.aligned;omega
  have c : Clock v j (t/12) := by
    have q := h.1
    rw [←l] at q
    intro k d i p
    rw [e.front _ _ (by omega)]
    exact q.clock h.2.1 k d i p
  have w := u.elapsed c
  have p := c (t/12) (Nat.le_refl _)
  have d := prior u c
  rw [l] at w p d
  apply combine d
  apply active w p
  intro i g
  rw [e.front _ _ (by omega)]
  exact h.2.2 i g

theorem occurs (h : Boot x T L b) (y : Row) (s : ListOf) :
    First (prepared x y T s) (address T s.length) (arrive T s b+27)
      (mod4 (count s b)) (value s b) := by
  obtain ⟨g,k,_⟩ := terminal s T b
  rw [←g,←residue s T b]
  apply event (route h k) _ (installed _ _ _ _)
  intro i l
  rw [install,if_neg (by omega),if_neg (by omega)]

def hit (x : Row) (t : Nat) (z : Fin 4) (b : Bool) :=
  Has (Rule30.run x t) (↑t) 10 (label z b)

def Located (x : Row) (t : Nat) (z : Fin 4) (b : Bool) :=
  hit x t z b ∧ ∀r,r≤t → ∀d c,hit x r d c → r=t ∧ d=z ∧ c=b

theorem iffHit (x : Row) (j : Int) (t : Nat) (z : Fin 4) (b : Bool) :
    hit (view x (j-36)) t z b ↔ Stamp (frame x t) j z b := by
  have v (i : Nat) : Rule30.run (view x (j-36)) t (↑t+↑i) =
      frame x t (j-36+↑i) := by
    rw [Station.moved,frame]
    congr 1
    omega
  constructor
  · intro h i l
    exact (h _ l).trans (v i)
  intro h i l
  exact (h _ l).trans (v i).symm

theorem First.located (h : First x j t z b) : Located (view x (j-36)) t z b := by
  refine ⟨(iffHit _ _ _ _ _).mpr h.2,?_⟩
  intro r l d c g
  have p := (iffHit _ _ _ _ _).mp g
  have e : r=t := by
    by_cases s : r<t
    · exact False.elim (h.1 r s d c p)
    omega
  subst r
  exact ⟨rfl,unique p h.2⟩

theorem located (h : Boot x T L b) (y : Row) (s : ListOf) :
    Located (view (prepared x y T s) (address T s.length-36)) (arrive T s b+27)
      (mod4 (count s b)) (value s b) :=
  (occurs h y s).located

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
