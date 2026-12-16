import Rule30.QueueVetoWire

/-! At a fixed command, freezing all lower tap values and the
head pin fixes the entire parsed tape, even if the other cells
and the eastern continuation vary arbitrarily. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)

variable {c : Clock} {x y : Row} {a d j k m : Nat} {u v : Word}

theorem digits (h : c.check x a j=true) (g : c.check y d j=true)
    (e : a%2^(k+1)=d%2^(k+1)) (l : k+1≤j)
    (t : ∀ i,k+1≤i → i<j → x (c.tap i)=y (c.tap i)) :
    a%2^j=d%2^j := by
  have w := above h g l e
  rw [Clock.check,c.band] at h g
  have z : ∀ i<j, c.row (c.offset a j) (c.tap i)=c.row (c.offset d j) (c.tap i) := by
    intro i hi
    have f := c.decreasing hi
    have p : c.tap i≤c.d := by unfold Clock.tap;omega
    rw [←h _ f p,←g _ f p]
    by_cases q : k+1≤i
    · exact t _ q hi
    exact w _ (c.decreasing (by omega)) p
  have s : c.check (c.row (c.offset a j)) d j=true :=
    (c.residue ..).mpr (Queue.Binary.same_taps z)
  rwa [c.test,c.offset_age,Nat.add_mul_mod_self_left] at s

open Queue.Binary in
theorem binaryFixed (h : parse c m x k u=true) (g : parse c m y k v=true)
    (lu : u.length≤capacity c m k) (lv : v.length≤capacity c m k)
    (t : ∀ i,k+1≤i → i<bits c m k v → x (c.tap i)=y (c.tap i)) : u=v := by
  have a : bits c m k u=bits c m k v := by unfold bits;omega
  rw [parse,a] at h
  have z := digits h g (by rw [digit,digit]) (by unfold bits;omega) t
  exact ((compare lu).mp z).2.symm

open Queue.Fast in
theorem queueFixed (h : c.parse x k u=true) (g : c.parse y k v=true)
    (t : ∀ i,k+1≤i → i<min (precision k u) (precision k v) → x (c.tap i)=y (c.tap i)) :
    u=v := by
  rw [Clock.parse] at h g
  rcases Nat.le_total (precision k v) (precision k u) with l|l
  · rw [Nat.min_eq_right l] at t
    have z := digits (reduce h l) g (by rw [digit,digit]) (by unfold precision;omega) t
    exact (comparison ..).mp z
  rw [Nat.min_eq_left l] at t
  have z := digits h (reduce g l) (by rw [digit,digit]) (by unfold precision;omega) t
  exact ((comparison ..).mp z.symm).symm

theorem held {r : Int} (h : Coupler.Panel x (r-31)) (g : Coupler.Panel y (r-31))
    (e : x r=y r) (i : Int) (l : i≤r) : x i=y i := by
  by_cases q : i=r
  · rwa [q]
  by_cases q : i≤r-31
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, i=r-31-↑j := ⟨(r-31-i).toNat,by omega⟩
    rw [h.1,g.1]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=r-31+1+↑j := ⟨(i-(r-31+1)).toNat,by omega⟩
  exact (h.2 j (by omega)).symm.trans (g.2 j (by omega))

private theorem west (c : Clock) (k i : Nat) (l : k+1≤i) :
    c.tap i≤c.tap (k+1) := by
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · exact Int.le_refl _
  exact Int.le_of_lt (c.decreasing e)

variable (hx : Coupler.Panel x (c.tap (k+1)-31))
  (hy : Coupler.Panel y (c.tap (k+1)-31))

include hx hy in
open Queue.Binary in
theorem binaryPanel (h : parse c m x k u=true) (g : parse c m y k v=true)
    (lu : u.length≤capacity c m k) (lv : v.length≤capacity c m k)
    (e : x (c.tap (k+1))=y (c.tap (k+1))) : u=v :=
  binaryFixed h g lu lv (fun i l _ => held hx hy e _ (west c k i l))

include hx hy in
theorem queuePanel (h : c.parse x k u=true) (g : c.parse y k v=true)
    (e : x (c.tap (k+1))=y (c.tap (k+1))) : u=v :=
  queueFixed h g (fun i l _ => held hx hy e _ (west c k i l))

end Rule30.QueueVeto.Wire
