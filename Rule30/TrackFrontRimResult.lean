import Rule30.TrackFrontRimReturn

namespace Rule30.TrackFront.Rim
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
open Coupler.Wicket.Compact (two)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 600000

variable {x : Row} {a : Int} {k n t v w z : Nat}

open Coupler.Wicket.Compact (read packed base literal)

def Possible (a : Int) (p n : Nat) :=
    ∃x, Base x a 2 ∧ word x a 198=two p%2^198 ∧ Returns x a n

theorem positive {p : Nat} (a : Int) (c : CheckReturn v n) (l : 4≤n)
    (e : v%2^198=two p%2^198) : Possible a p n := by
  let w := fun _ : Nat => v
  have b : Base (read a w 0) a 2 := base a w 0
  exact ⟨_,b,(packed a w 0 _).trans e,closes c l b (packed a w 0 _)⟩

theorem limit {p : Nat} (h : fails p n=true) (l : n≤22)
    (s : Possible a p k) : k<176+n := by
  obtain ⟨x,_,e,r⟩ := s
  by_cases g : 176+n≤k
  · exact False.elim (exclude h l e (literal r.2.2.2 g).symm)
  omega

theorem sharp (a : Int) :
    Possible a 0 191 ∧ (∀k,Possible a 0 k → k≤191) ∧
    Possible a 11 196 ∧ (∀k,Possible a 11 k → k≤196) := by
  refine ⟨?_,fun k s => Nat.le_of_lt_succ (limit first (by decide) s),
    ?_,fun k s => Nat.le_of_lt_succ (limit other (by decide) s)⟩
  · exact positive (v:=two 0+2*2^198) a (by decide +kernel) (by decide) (by decide)
  · exact positive (v:=two 11+14*2^198) a (by decide +kernel) (by decide) (by decide)

theorem changed : modified%2^191=two 0%2^191 ∧ modified%2^192≠two 0%2^192 := by decide

theorem return197 (a : Int) :
    ∃x, Returns x a 197 ∧ word x a 191=two 0%2^191 ∧
      ∀i, a+219≤i → x i=false := by
  let w := fun _ : Nat => modified
  have b : Base (read a w 0) a 2 := base a w 0
  refine ⟨_,longer b (packed a w 0 _),(packed a w 0 _).trans changed.1,?_⟩
  intro i l
  rw [Coupler.Wicket.Compact.read,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show modified<2^219 by decide)
     (Nat.pow_le_pow_right (by decide) (by omega)))

open Coupler.Wicket.Compact (Chart)
open Coupler.Wicket (ready)

/-- Treat the original external column as one more internal column. -/
def wide (t : Nat) := two (t%22) + 2^199*((0x1048b2:Nat).testBit (t%22)).toNat

private theorem table : ∀t : Fin 22,Coupler.Wicket.Compact.Check wide 199 t.val := by decide +kernel

theorem external (a : Int) : Chart a 199 2 wide := by
  refine ⟨by decide,?_,?_,?_,?_,?_⟩
  · have d : ∀t : Fin 23,wide t.val<2^200 := by decide +kernel
    exact fun t l => d ⟨t,by omega⟩
  · apply ready (base a wide 0)
    rw [packed];decide +kernel
  · intro j l
    rw [Coupler.Wicket.Compact.read,if_neg (by omega),show (a+3-a).toNat=3 by omega]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel
  · intro t l
    exact Coupler.Wicket.Compact.edge (table ⟨t,l⟩) a
  intro j _
  rw [Coupler.Wicket.Compact.read,Coupler.Wicket.Compact.read,if_neg (by omega),if_neg (by omega)]
  rfl

end Rule30.TrackFront.Rim
