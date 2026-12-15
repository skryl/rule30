import Rule30.WatchHeadCanalLatchHeader

/-! The western trace agrees at all ordinary ticks with a
fixed small reference. In particular the moving tap for address
nine and the entire nine-bit input to the latch are uniform. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Flare
open Fast (Clock Top)
open Ruler (frame)
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (walk)
set_option maxRecDepth 6500

def small := 0xd0e6e65

theorem packed : Top Dual.origin.x (-13) small := by
  intro i
  by_cases h : i<28
  · exact (show ∀j : Fin 28,Dual.origin.x (-13+↑j.val)=small.testBit j.val by decide +kernel) ⟨i,h⟩
  change Rounds.install 0 0x34 (-13+↑i)=_
  rw [Rounds.install,if_neg (by unfold Flare.site;omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x34<2^6)
      (Nat.pow_le_pow_right (by decide) (by unfold Flare.site;omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : small<2^28)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem located : Dual.origin.tap 10= -13 :=
  Dual.origin.locate packed 10 (by decide +kernel)

variable (n : Nat)

private theorem seam (t : Nat) (i : Int) (l : Flare.site 0≤i) (u : i≤Flare.site 0+1) :
    frame (seed n) t i=frame Dual.origin.x t i := by
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=Flare.site 0+↑k := ⟨(i-Flare.site 0).toNat,by omega⟩
  have a : ∀j≥Flare.site 0,frame (seed n) (2*(t/2)) j=seed n j := (origin n).fixed _
  have b : ∀j≥Flare.site 0,frame Dual.origin.x (2*(t/2)) j=Dual.origin.x j := Dual.origin.fixed _
  conv => lhs;arg 2;rw [show t=2*(t/2)+t%2 by omega]
  conv => rhs;arg 2;rw [show t=2*(t/2)+t%2 by omega]
  rw [Ruler.add,Ruler.add,Ruler.same a _ _ l,Ruler.same b _ _ l]
  rcases (show t%2=0 ∨ t%2=1 by omega) with e|e
  · rw [e,Ruler.origin,Ruler.origin,startBit]
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · rw [show zero n 0=false by simp [zero,length]]
      decide +kernel
    rw [show zero n 1=false by simp [zero,length];omega]
    decide +kernel
  rw [e,header]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [show one n 0=true by simp [one,length]]
    decide +kernel
  rw [show one n 1=true by simp [one,length]]
  decide +kernel

theorem shared (t : Nat) (i : Int) (l : i≤Flare.site 0+1) :
    frame (seed n) t i=frame Dual.origin.x t i := by
  induction t generalizing i with
  | zero =>
    by_cases h : i<Flare.site 0
    · rw [Ruler.origin,Ruler.origin]
      exact (baseSeed n _ h).trans ((Rounds.base 0 0x34) _ h).symm
    exact seam n _ _ (by omega) l
  | succ t ih =>
    by_cases h : i<Flare.site 0
    · rw [update,update,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    exact seam n _ _ (by omega) l

theorem trace (t : Nat) (i : Int) (l : i≤Flare.site 0+1) :
    (origin n).row t i=Dual.origin.row t i :=
  shared n (2*t) i l

theorem tap : (origin n).tap 10= -13 := by
  apply Rightmost.unique ((origin n).change 10)
  have b := Dual.origin.change 10
  rw [located] at b
  constructor
  · have p := trace n 0 (-13) (by unfold Flare.site;omega)
    rw [Clock.zero,Clock.zero] at p
    rw [trace n _ _ (by unfold Flare.site;omega),p]
    exact b.1
  intro i h
  by_cases l : i≤Flare.site 0+1
  · have p := trace n 0 i l
    rw [Clock.zero,Clock.zero] at p
    rw [trace n _ _ l,p]
    exact b.2 _ h
  exact (origin n).fixed _ _ (by change Flare.site 0≤_;omega)

def profile (a b : Bool) := if a then (if b then 359 else 150) else (if b then 363 else 470)
def codeAge (a b : Bool) := 142+2*a.toNat+16*b.toNat

theorem reading (a b : Bool) :
    word ((origin n).row (codeAge a b)) (-13) 9=profile a b := by
  rw [Dual.Guard.same (y:=Dual.origin.row (codeAge a b))
    (fun i _ h => trace n _ _ (by unfold Flare.site;omega))]
  change word (frame Dual.origin.x (2*codeAge a b)) (-13) 9=_
  rw [Rounds.packed (packed.run (2*codeAge a b))]
  cases a <;> cases b <;> decide +kernel

end Rule30.Cable.Latch
