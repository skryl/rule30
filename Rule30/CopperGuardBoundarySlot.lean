import Rule30.CopperGuardBoundary

/-!
Choose a raw letter address solely from the equality input (Y,Y).
It lies beyond the whole first sweep on X≤Y. On X>Y it lands on
the first low of a real data block, without inspecting that low.
-/
namespace Rule30.Copper.GuardBoundary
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
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

def cells (x y : Nat) := 2^((Universal.number compare (start x y)).log2+1)
def unit : Nat := 3518437309546496+16*2097152
def slot (y : Nat) := (cells y y+2)*unit

theorem eleven (p x y i n : Nat) :
    11*Universal.pack p x y i 0 0≤Universal.pack p (x+1+n) y i 0 0 := by
  induction n with
  | zero => rw [Nat.add_zero,Universal.X];exact Nat.le_refl _
  | succ n ih => rw [←Nat.add_assoc,Universal.X];omega

theorem times_four {u v : Nat} (h : 0<u) (e : 11*u≤v) :
    4*2^(u.log2+1)≤2^(v.log2+1) := by
  have b := Nat.log2_self_le (Nat.ne_of_gt h)
  have g : u.log2+2≤v.log2 := by
    apply (Nat.le_log2 (show v≠0 by omega)).mpr
    rw [Nat.pow_add]
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ g)
  rw [show (u.log2+2).succ=2+(u.log2+1) by omega,Nat.pow_add] at z
  exact z

theorem jumps {x z : Nat} (h : z<x) (y : Nat) :
    4*cells z y≤cells x y := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show z+1≤x from h)
  exact times_four (power (Universal.data compare) z y 0)
    (eleven (Universal.data compare) z y 0 n)

theorem length (x y : Nat) :
    (data x y).length=cells x y*unit+(unit+2*2097152) := by
  let n := Universal.number compare (start x y)
  have e : (tape x y).length=
      8*((cells x y+1)*3518437309546496+(cells x y*33554432+37748736)) :=
    Universal.binary_input n
  rw [records] at e
  unfold unit
  omega

theorem fromReference (y : Nat) :
    slot y=(data y y).length+3518437338906624 := by
  rw [slot,length]
  unfold unit
  omega

theorem present {x y : Nat} (h : y<x) : (data x y)[slot y]?=some false := by
  have d := jumps h y
  have g : 0<cells y y := Nat.two_pow_pos _
  have l : cells y y+2<cells x y := by omega
  have u := binary_bit Universal.program (Universal.initial compare (start x y))
    (Universal.active compare (start x y)) (cells y y+2)
    (by rw [Weave.Counter.width,Weave.Counter.level,Universal.initial,Nat.max_zero];exact l)
  rw [Universal.binary_payload,Universal.binary_base] at u
  exact u

theorem absent {x y : Nat} (h : x≤y) : (data x y).length<slot y := by
  have d : cells x y≤cells y y := by
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · have := jumps l y;omega
    exact Nat.le_refl _
  rw [length,slot]
  unfold unit
  omega

theorem actual (x y : Nat) : slot y<(data x y).length ↔ y<x := by
  constructor
  · exact fun l => Nat.lt_of_not_ge (fun h => Nat.lt_asymm l (absent h))
  intro h
  exact (List.getElem?_eq_some_iff.mp (present h)).choose

theorem even (y : Nat) : slot y%2=0 := by
  rw [slot]
  unfold unit
  omega

end Rule30.Copper.GuardBoundary
