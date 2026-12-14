import Rule30.Quad.GliderRhythmFront

/-!
Seven ticks turn the literal bit left by the contact into a
three-bit signal. Exhaustive verification needs just five
additional, unconstrained cells beyond the block.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler
open Courier (Below rewind)

def band (b : Bool) := 0xa07+1024*b.toNat
def signal (b : Bool) := 6+b.toNat

private theorem checkBand (b : Bool) (k : Fin 32) (t : Fin 7) :
    let a := join 1 12 (band b) k.val
    agree 3 (evolve a 7) (signal b)=true ∧
      agree 2 (evolve a t.val) (evolve (band false) t.val)=true := by
  decide +revert +kernel

variable {x y : Row} {j : Int} {q b : Bool}

theorem buffer (h : Has x j 12 (band b)) :
    Has (frame x 7) j 3 (signal b) ∧
    ∀ t<7, Has (frame x t) j 2 (evolve (band false) t) := by
  let f (i : Nat) := x (j+12+↑i)
  have e : Has x (j+↑(12:Nat)) 5 (pack f 5) := by
    intro i hi
    simp [pack_bit,hi,f]
  let z : Fin 32 := ⟨pack f 5,pack_lt f 5⟩
  constructor
  · exact (after (h.append e) 7 (m:=3) (by decide)).replace (Nat.le_refl _)
      (checkBand b z 0).1
  intro t ht
  exact (after (h.append e) t (m:=2) (by omega)).replace (Nat.le_refl _) (checkBand b z ⟨t,ht⟩).2

def carton (a : Nat) (j : Int) : Row := fun i => a.testBit (i-j).toNat

theorem cartonWith (a n t : Nat) (j : Int) (y : Row) :
    Has (rewind (carton a j) y j t) j n a := by
  intro i hi
  rw [Courier.rewind_high _ _ _ _ _ (by omega),carton,show (j+↑i-j).toNat=i by omega]

def reserve (j : Int) (y : Row) := rewind (carton (band false) j) y j 7

theorem guarded (h : Below x (reserve j y) (j+10)) (a : x (j+10)=b)
    (c : x (j+11)=true) : Has x j 12 (band b) := by
  have same : Has (reserve j y) j 10 (band b) :=
    (cartonWith (band false) 10 7 j y).replace (Nat.le_refl _) (by cases b <;> decide)
  intro i hi
  by_cases small : i<10
  · rw [h _ (by omega)]
    exact same i small
  rcases (show i=10 ∨ i=11 by omega) with rfl|rfl
  · rw [show j+↑(10:Nat)=j+10 by omega,a]
    cases b <;> decide
  rw [show j+↑(11:Nat)=j+11 by omega,c]
  cases b <;> decide

theorem buffered (h : Below x (reserve j y) (j+10)) (a : x (j+10)=b)
    (c : x (j+11)=true) :
    Has (frame x 7) j 3 (signal b) ∧ Below (frame x 7) y j := by
  obtain ⟨s,t⟩ := buffer (guarded h a c)
  have u := (buffer (cartonWith (band false) 12 7 j y)).2
  have g : Below (frame x 7) (frame (reserve j y) 7) j := by
    apply sameLow (h.mono (by omega))
    intro i hi
    have e (k : Nat) (hk : k<2) := (t i hi k hk).symm.trans (u i hi k hk)
    have lo := e 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at lo
    have hi := e 1 (by decide)
    rw [Int.natCast_one] at hi
    exact ⟨lo,by rw [lo,hi];rfl⟩
  refine ⟨s,?_⟩
  intro i hi
  exact (g _ hi).trans (Courier.rewind_low _ _ _ _ _ hi)

end Rule30.Quad.Glider.Rhythm
