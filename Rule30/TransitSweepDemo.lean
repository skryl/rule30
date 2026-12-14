import Rule30.TransitSweepExample

/-!
Check the addresses, delays, start phases and gate signs of the
first two linked gates. All launches of these gates are covered
by the same infinite simulation and handoff theorems.
-/
namespace Rule30.Transit.Sweep.Example
open Carrier (ray)
open Wake (tap Rail book)
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

theorem gate_eq (a b : Gate) (h : a.z=b.z ∧ a.left=b.left ∧ a.right=b.right) : a=b := by
  cases a;cases b
  exact Gate.mk.injEq .. ▸ h

def cell : Nat → Nat
  | 0 => 3
  | 1 => 8
  | 2 => 29
  | 3 => 400
  | _ => 87867

def lock (i : Nat) := if i≤4 then 0 else Wake.cost (2^i)

theorem placed (i : Nat) (le : i≤4) : Certified i (cell i) := by
  obtain ⟨e,f,g,h,j⟩ := cells
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact e
  · exact f
  · exact g
  · exact h
  exact j

def system : Device where
  row := source
  a := 0
  live := edge
  settle := lock
  mono := by
    intro i j le
    unfold lock
    split
    · exact Nat.zero_le _
    rw [if_neg (by omega : ¬j≤4)]
    exact Wake.cost.mono le
  safe := by
    intro i
    unfold lock
    split
    next le => rw [Wake.start,(placed i le).1];exact (placed i le).2
    exact Wake.ready edge i

def value (t i : Nat) := (packed (t%32)).testBit (cell i)

theorem sample (t i : Nat) (le : i≤4) : book source 0 t i=value t i := by
  have e : system.settle i≤t := by change lock i≤t;rw [lock,if_pos le];omega
  have f : book source 0 t i=Wake.raw source 0 t i := system.actual e
  have c : Wake.Closed source 32 87867 := cells.2.2.2.2.2.double
  have small : cell i≤87867 := by
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;> decide
  have h := (c.multiple (t/32)).repeat (t%32) (cell i) (by omega)
  rw [Nat.mod_add_div] at h
  rw [f,Wake.raw,(placed i le).1,value,bit,h]

def distance (n : Nat) := (cell (level (n+1))-cell (level n)-2)/2

theorem delay_eq (n : Nat) (lo : n≤1) : flight system n=distance n := by
  change (tap source 0 (level (n+1))-tap source 0 (level n)-2).toNat/2=_
  rw [(placed _ (by unfold level;omega : level n≤4)).1,
    (placed _ (by unfold level;omega : level (n+1)≤4)).1]
  unfold distance
  omega

def data (n b q j : Nat) :=
  value (launch n b q+if j<2 then 0 else distance n) (level n+j)

def written (n b q : Nat) :=
  value (launch n b q+distance n+1) (level (n+1))

def toggle (n b q : Nat) := data n b q 2 ^^ written n b q

theorem line_eq (n b q j : Nat) (l : n≤1) (u : j≤2) :
    line system n b q j=data n b q j := by
  rw [line,delay,delay_eq n l]
  exact sample _ _ (by unfold level;omega)

theorem change_eq (n b q : Nat) (l : n≤1) :
    change system n b q=toggle n b q := by
  rw [change,line_eq _ _ _ _ l (by decide),hit,delay_eq n l,toggle]
  exact congrArg _ (sample _ _ (by unfold level;omega))

private theorem early : start system 0=0 := by
  rw [start,pick,show period 0-1=0 by rfl,Odometer.first]
  rfl

private theorem found (t : Nat) : good system 1 t=sum (toggle 1 t) := by
  rw [good.odd]
  exact congrArg sum (funext (fun q => change_eq 1 t q (by decide)))

private theorem first :
    good system 1 17=false ∧ good system 1 18=false ∧ good system 1 19=true := by
  rw [found,found,found]
  decide +kernel

private theorem place (f : Nat → Bool) (a : f 0=false) (b : f 1=false) (c : f 2=true) :
    Odometer.first f 3=2 := by
  simp [Odometer.first,a,b,c]

private theorem settle_at (f : Nat → Bool) (h : f 17=false ∧ f 18=false ∧ f 19=true) :
    Odometer.first (fun k => f (17+k)) 3=2 :=
  place _ h.1 h.2.1 h.2.2

private theorem exact_start (x : Device)
    (a : max (x.settle (level 2)) (start x 0+period 1+flight x 0+1)=17)
    (h : good x 1 17=false ∧ good x 1 18=false ∧ good x 1 19=true) : start x 1=19 := by
  rw [start,pick,a,show period 1-1=3 by rfl,settle_at _ h]

theorem starts : start system 0=0 ∧ start system 1=19 := by
  refine ⟨early,exact_start system ?_ first⟩
  rw [early,delay_eq _ (by decide)]
  rfl

def diagram (n b : Nat) := signs (data n b 0 0) (data n b 0 1) (data n b 1 1)
  (toggle n b 0) (toggle n b 1) (toggle n b 2)

theorem model (n b : Nat) (l : n≤1) (e : start system n=b) :
    gate system n=diagram n b := by
  rw [gate,e,calibrate,line_eq _ _ _ _ l (by decide),line_eq _ _ _ _ l (by decide),
    line_eq _ _ _ _ l (by decide),change_eq _ _ _ l,change_eq _ _ _ l,change_eq _ _ _ l]
  rfl

theorem gates :
    gate system 0=⟨true,true,false⟩ ∧ gate system 1=⟨true,false,true⟩ := by
  rw [model 0 0 (by decide) starts.1,model 1 19 (by decide) starts.2]
  constructor <;> apply gate_eq <;> decide +kernel

end Rule30.Transit.Sweep.Example
