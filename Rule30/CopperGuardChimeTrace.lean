import Rule30.CopperGuardChime

/-!
A variable rank observed at site zero. The laboratory column is used
continuously. No schedule, rank test or reference history is supplied.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

def Broken (x : Row) (t : Nat) :=
  11≤t ∧ run x t 0≠run x (t-11) 0

def First (x : Row) (t : Nat) := Broken x t ∧ ∀ u<t, ¬Broken x u

def Rings (x : Row) := ∃ t, Broken x t

variable (p : Program)

def tap (j : Nat) := (baseClock p).tap j
def time (j : Nat) := (-(tap p j)).toNat
def view (a : Nat) := (baseClock p).row a

theorem silent : ¬Rings (view p 0) := by
  rintro ⟨t,u,v⟩
  rw [view,Clock.zero] at v
  exact v (by change run (stock p) t 0=run (stock p) (t-11) 0
              simpa only [Nat.sub_add_cancel u] using pulse p (t-11))

theorem west (j : Nat) : tap p j+↑j<15 := by
  induction j with
  | zero =>
    have h := ((baseClock p).change 0).1
    rw [tap,Int.natCast_zero,Int.add_zero]
    exact Int.lt_of_not_ge (fun u => h ((baseClock p).fixed _ _ u))
  | succ j ih =>
    have u := (baseClock p).decrease j
    unfold tap at *
    omega

theorem deep {j : Nat} (l : 25≤j) :
    11≤time p j ∧ ↑(time p j) = -tap p j ∧ j≤time p j+14 := by
  have h := west p j
  unfold time
  omega

theorem later {j k : Nat} (l : 25≤j) (e : j<k) : time p j<time p k := by
  have u := deep p l
  have v := deep p (show 25≤k by omega)
  have h : tap p k<tap p j := (baseClock p).decreasing e
  omega

theorem shifted (n j k : Nat) :
    Rightmost (view p (n+2^j*(2*k+1))) (view p n) (tap p j) := by
  constructor
  · rw [view,view,tap,Clock.stride,decide_eq_true (by omega),Bool.xor_true]
    simp
  exact (baseClock p).periodic n j _

theorem arriving {j : Nat} (l : 25≤j) {x y : Row} (h : Rightmost x y (tap p j)) :
    (∀ t<time p j, run x t 0=run y t 0) ∧ run x (time p j) 0≠run y (time p j) 0 := by
  have w := deep p l
  constructor
  · intro t u
    have z := (Ruler.front h t).2 (-↑t) (by omega)
    simpa only [frame,show -↑t + (↑t:Int)=0 by omega] using z
  have z := (Ruler.front h (time p j)).1
  simpa only [frame,show tap p j+↑(time p j)=0 by omega] using z

theorem first {j : Nat} (l : 25≤j) (k : Nat) :
    First (view p (2^j*(2*k+1))) (time p j) := by
  have g := shifted p 0 j k
  rw [Nat.zero_add] at g
  obtain ⟨a,b⟩ := arriving p l g
  have u := (deep p l).1
  have z (t : Nat) (e : 11≤t) :
      run (view p 0) t 0=run (view p 0) (t-11) 0 := by
    apply Classical.byContradiction
    exact fun f => silent p ⟨t,e,f⟩
  refine ⟨⟨u,?_⟩,?_⟩
  · rwa [a (time p j-11) (by omega),←z _ u]
  rintro t r ⟨e,f⟩
  apply f
  rw [a t r,a _ (by omega),z _ e]

end Rule30.Copper.GuardChime
