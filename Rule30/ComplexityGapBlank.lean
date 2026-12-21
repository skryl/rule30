import Rule30.ComplexityGapPair

/-! Two different markings at address 1 cannot both retain a second
permanent guard at address 8 under a common nonblank western input.
A 64-state certificate compares their two four-tick decoders. Positive
ranks decrease strictly. At rank zero the first marking stays constant. -/
namespace Rule30.Complexity.Gap.Pair
open Carrier Odd
set_option Elab.async false
set_option maxHeartbeats 3100000

def index (u : Key) := u.1.toNat+2*u.2.1.toNat+4*u.2.2.toNat
def pos (u v : Key) := index u+8*index v
def rank (u v : Key) :=
  ((0x1100001011111111012224500122245001221630014466301155331301000030 : Nat) >>>
    (4*pos u v)) % 16
def mode (u v : Key) := (0x3d0000000000003c : Nat).testBit (pos u v)

private theorem table (u v : Key) (a b : Bool) (h : edges u v a b=true) :
    let w := next u a
    let z := next v b
    (0<rank u v → 0<rank w z ∧ rank w z<rank u v) ∧
    (rank w z=0 → pos w z≠0 ∧ bit u a=mode w z ∧
       (pos u v≠0 → bit u a=mode u v)) := by
  rcases u with ⟨e,f,g⟩
  rcases v with ⟨i,j,k⟩
  decide +revert +kernel

variable {x y : Row}

def score (x y : Row) (t : Nat) := rank (key x t) (key y t)

theorem Two.zero (h : Two x y) (t : Nat) : score x y t=0 := by
  suffices lim : ∀n t,score x y t=n → n=0 from lim _ t rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t e
    by_cases z : n=0
    · exact z
    have g : 0<score x y t := by omega
    have m : 0<score x y (t+1) ∧ score x y (t+1)<score x y t :=
      (table _ _ _ _ (h.step t)).1 g
    have r := ih _ (by rw [←e];exact m.2) (t+1) rfl
    omega

theorem Two.lock (h : Two x y) (t : Nat) : ray x t 1=ray x (t+1) 1 := by
  have g := (table _ _ _ _ (h.step t)).2 (h.zero (t+1))
  have j := (table _ _ _ _ (h.step (t+1))).2 (h.zero (t+2))
  exact (decode h.x8 t).2.trans (g.2.1.trans
    ((j.2.2 g.1).symm.trans (decode h.x8 (t+1)).2.symm))

theorem Two.empty (h : Two x y) (t : Nat) (j : Int) (l : j≤0) :
    ray x t j=false := by
  have a (r : Nat) : ray x r (-1)=false := by
    have e := h.lock r
    rw [advance,show (1:Int)-1=0 by decide,h.x0,show (1:Int)-2= -1 by decide] at e
    cases u : ray x r 1 <;> simp_all [localRule]
  have b (d r : Nat) : cell x 0 d r=false := by
    induction d using Nat.strongRecOn generalizing r with
    | ind d ih =>
      match d with
      | 0 => exact h.x0 r
      | 1 => exact a r
      | d+2 =>
        rw [back x 0 d,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
        rfl
  have u := b (-j).toNat t
  rwa [cell,show (0:Int)-↑(-j).toNat=j by omega] at u

theorem obstruction (g : Agree 0 x y) (a : low x 0) (b : low x 8)
    (c : low y 8) (r : x 1≠y 1) : ∀j≤(0:Int),x j=false := by
  intro j l
  simpa [ray,run] using (Two.prepare g a b c r).empty 0 j l

end Rule30.Complexity.Gap.Pair
