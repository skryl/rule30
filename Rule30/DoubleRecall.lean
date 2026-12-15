import Rule30.DoubleDetector
import Rule30.DoublePortCore

/-!
Read a signed date using just a present row and its right edge.
No history or zero schedule is supplied to this reader. Negative
dates use the unique inverse on rows with a blank right exterior.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass Ruler
open Four.Signed (earlier East)
open Switch (Strip)

def Edge (x : Row) (r : Int) := x r=true ∧ ∀ j>r, x j=false

theorem Edge.unique {x : Row} {i j : Int} (a : Edge x i) (b : Edge x j) : i=j := by
  by_cases p : i<j
  · have := (a.2 j p).symm.trans b.1
    contradiction
  by_cases q : j<i
  · have := (b.2 i q).symm.trans a.1
    contradiction
  omega

def header (x : Row) (r : Int) :=
  Watched.pack (List.ofFn fun i : Fin 28 => x (r-27+i.val))

theorem strip_edge {x : Row} {j : Int} {w : Nat}
    (h : Strip x j w) (b : 2^27≤w ∧ w<2^28) : Edge x (j+27) := by
  constructor
  · rw [show j+27=j+↑(27:Nat) by rfl,h,Nat.testBit_to_div_mod]
    exact decide_eq_true (by omega)
  intro i hi
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=j+↑k := ⟨(i-j).toNat,by omega⟩
  rw [h]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.2
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem strip_header {x : Row} {j : Int} {w : Nat}
    (h : Strip x j w) (b : w<2^28) : header x (j+27)=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [header,Watched.pack_bit]
  by_cases hi : i<28
  · rw [List.getElem?_eq_getElem (by simp;omega)]
    simp only [Option.getD_some,List.getElem_ofFn,Int.add_sub_cancel]
    exact h i
  rw [List.getElem?_eq_none (by simp;omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

private theorem recover_frame {y : Row} (e : East y) (n : Nat) :
    earlier (frame y n) n=y := by
  let x := earlier (frame y n) n
  have a : East x := earlier.east (e.after n) n
  have u : frame x n=frame y n := earlier.after (e.after n) n 0
  by_cases h : x=y
  · exact h
  obtain ⟨i,d⟩ := exists_rightmost (r:=53) h fun j hj =>
    (a j (by omega)).trans (e j (by omega)).symm
  exact False.elim ((front d n).1 (congrFun u i))

def rewind (x : Row) (r : Int) (n : Nat) : Row :=
  fun j => earlier (fun i => x (i+(r-53))) n (j-(r-53-n))

theorem rewind.exact {y : Row} {r : Int} {n : Nat}
    (e : ∀ j>r-↑n, y j=false) : rewind (run y n) r n=y := by
  let z : Row := fun j => y (j+(r-53-n))
  have a : East z := fun j hj => e _ (by omega)
  have k : (fun i => run y n (i+(r-53)))=frame z n := by
    funext i
    dsimp only [frame,z]
    rw [Switch.translate,show i+↑n+(r-53-↑n)=i+(r-53) by omega]
  funext j
  rw [rewind,k,recover_frame a]
  simp only [z,Int.sub_add_cancel]

def recall (x : Row) (r z : Int) :=
  if 0≤z then run x z.toNat else rewind x r (-z).toNat

/-- The first date is encoded by the edge. The reader only needs
a bound on the gap to the second interval. -/
def firstDate (r : Int) : Int := (170-r)/64

def findDate (x : Row) (r : Int) (fuel : Nat) (f : Nat → Bool) : Option Int :=
  let date := fun k : Nat => firstDate r+↑k
  let tag := fun k => signal (recall x r (64*date k))
  ((List.range (fuel+1)).find? fun k => f (tag k)).map date

theorem findDate.found {x : Row} {r : Int} {fuel : Nat} {f : Nat → Bool} {t : Int}
    (lo : firstDate r≤t) (hi : t≤firstDate r+↑fuel)
    (h : f (signal (recall x r (64*t)))=true) :
    ∃ i, findDate x r fuel f=some i ∧ f (signal (recall x r (64*i)))=true := by
  let p := fun k : Nat => f (signal (recall x r (64*(firstDate r+↑k))))
  have e : ((List.range (fuel+1)).find? p).isSome=true := by
    rw [List.find?_isSome]
    refine ⟨(t-firstDate r).toNat,List.mem_range.mpr (by omega),?_⟩
    simpa only [p,show firstDate r+↑(t-firstDate r).toNat=t by omega] using h
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp e
  have result : p k=true := List.find?_some hk
  refine ⟨firstDate r+↑k,?_,result⟩
  unfold findDate
  change ((List.range (fuel+1)).find? p).map _=_
  rw [hk]
  rfl

def decodeWith (restore : Fin 16 → Int → Int → State) (x : Row) (r : Int) (fuel : Nat) :
    Option State := do
  let a : Fin 16 := ⟨Port.readA (header x r)%16,by omega⟩
  let i ← findDate x r fuel fun v => decide (v%2=1)
  let j ← findDate x r fuel fun v => decide (2≤v)
  return restore a i j

end Rule30.Double
