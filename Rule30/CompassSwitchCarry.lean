import Rule30.CompassSwitchEncoding
import Rule30.Odometer

/-!
Each power of two steps changes a new carry site. The left tail
moves by 157 sites in the frame every step. A length-eight prefix
distinguishes its reference phase from every nonzero displacement.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler
open Four.Signed (East tape)

def delay (i : Nat) := 64*2^i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem witness : ∀ r : Fin 155, r.val≠0 →
    ¬∀ k : Fin 8, Quick.Decade.ground 0 k.val=Quick.Decade.ground 0 (k.val+r.val) := by decide +kernel

private theorem reduce (n : Nat) : Quick.Decade.ground 0 n=Quick.Decade.ground 0 (n%155) := by
  rw [← Four.Signed.tape.bit,← Four.Signed.tape.bit]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [tape,List.length_ofFn,Nat.mod_mod]

private theorem shift (i : Nat) : 157*2^i%155≠0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ,← Nat.mul_assoc];omega

theorem different (u : Bool) (i : Nat) :
    ∃ k : Nat, k≤7 ∧ frame (seed u) (delay i) (-2263-157*↑(2^i:Nat)-k)≠
      seed u (-2263-157*↑(2^i:Nat)-k) := by
  let d := 157*2^i
  obtain ⟨k,h⟩ := Classical.not_forall.mp (witness ⟨d%155,by omega⟩ (shift i))
  refine ⟨k.val,by omega,?_⟩
  have a := page.west u ↑(2^i:Nat) k.val
  rw [page.pos,show cut ↑(2^i:Nat)= -2263-157*↑(2^i:Nat) from rfl] at a
  rw [delay,a,show (-2263:Int)-157*↑(2^i:Nat)-k.val= -2263-↑(k.val+d:Nat)
    by unfold d;omega,seed.west,reduce (k.val+d),
    show (k.val+d)%155=(k.val+d%155)%155 by omega,← reduce]
  exact h

def changed (u : Bool) (i k : Nat) :=
  frame (seed u) (delay i) (7-k) ^^ seed u (7-k)

def index (u : Bool) (i : Nat) :=
  Odometer.first (changed u i) (2277+157*2^i)

def ray (u : Bool) (i : Nat) : Int := 7-index u i

theorem bound (u : Bool) (i : Nat) : index u i≤2277+157*2^i :=
  (Odometer.first_spec ..).1

theorem edge (u : Bool) (i : Nat) :
    Rightmost (frame (seed u) (delay i)) (seed u) (ray u i) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed u i) (2277+157*2^i)
  have e0 (j : Int) (hj : j>ray u i) :
      frame (seed u) (delay i) j=seed u j := by
    by_cases hi : 7<j
    · obtain ⟨k,rfl⟩ : ∃ k : Nat, j=8+↑k := ⟨(j-8).toNat,by omega⟩
      exact (repeated (seed.armed u) (2^i) k).trans (seed.armed u k).symm
    have h := prior (7-j).toNat (by unfold ray index at hj;omega)
    rw [changed,show (7:Int)-↑(7-j).toNat=j by omega] at h
    simpa [Odometer.blank] using h
  refine ⟨?_,e0⟩
  intro eq
  have p : changed u i (index u i)=false := by
    unfold ray at eq
    simp [changed,eq]
  have l : index u i=2277+157*2^i := last p
  obtain ⟨k,lo,h⟩ := different u i
  apply h
  by_cases a : k=7
  · rw [show (-2263:Int)-157*↑(2^i:Nat)-k=ray u i by unfold ray;omega]
    exact eq
  exact e0 _ (by unfold ray;omega)

private theorem back {x y : Row} (hx : East x) (hy : East y)
    {t : Nat} {r : Int} (h : Rightmost (frame x t) (frame y t) r) :
    Rightmost x y r := by
  have g := reverse hx hy t (r:=r+1) (fun j l => h.2 _ (by omega))
  refine ⟨?_,fun _ l => g _ (by omega)⟩
  intro e
  apply h.1
  apply same (a:=r) _ t _ (by omega)
  intro k hk
  by_cases c : k=r
  · rwa [c]
  exact g _ (by omega)

theorem jump (u : Bool) (z : Int) (i : Nat) :
    Rightmost (page u (z+↑(2^i:Nat))) (page u z) (ray u i) := by
  obtain ⟨m,rfl|rfl⟩ : ∃ m : Nat, z=↑m ∨ z= -↑m := ⟨_,Int.natAbs_eq z⟩
  · rw [← Int.natCast_add,page.pos,page.pos,Nat.mul_add,Nat.add_comm,add]
    exact front (edge u i) _
  apply back (t:=64*m) (page.east u _) (page.east u _)
  rw [page.after,page.after,show -(m:Int)+↑(2^i:Nat)+↑m=↑(2^i:Nat) by omega,
    show -(m:Int)+↑m=0 by omega,page.zero,page.pos]
  exact edge u i

theorem grows (u : Bool) (i : Nat) : ray u (i+1)<ray u i := by
  let x := page u 0
  let y := page u ↑(2^i:Nat)
  let z := page u ↑(2^(i+1):Nat)
  have a : Rightmost y x (ray u i) := by
    simpa only [Int.zero_add] using jump u 0 i
  have c : Rightmost z x (ray u (i+1)) := by
    simpa only [Int.zero_add] using jump u 0 (i+1)
  have d : Rightmost z y (ray u i) := by
    unfold z
    rw [Nat.pow_succ,Nat.mul_two,Int.natCast_add]
    exact jump ..
  by_cases lt : ray u i<ray u (i+1)
  · exact False.elim (c.1 ((d.2 _ lt).trans (a.2 _ lt)))
  by_cases eq : ray u i=ray u (i+1)
  · rw [← eq] at c
    exact False.elim (c.1 ((show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ d.1 a.1))
  omega


theorem far (u : Bool) (i : Nat) : ray u i≤7-(i:Int) := by
  induction i with
  | zero => unfold ray;omega
  | succ i ih => have := grows u i;omega

end Rule30.Rotor.Front.Pair.Compass.Switch
