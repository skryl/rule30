import Rule30.CompassDuplexEncoding
import Rule30.Odometer

/-!
Unbounded carry distances on each of the four physical controllers.
The periods on the two sides are incompatible at every power-of-two
number of returns. Each doubling selects a strictly farther raw cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler

def delay (i : Nat) := 310*2^i

private def residues :=
  [310,620,1240,518,1036,110,220,440,880,1760,1558,1154,346,692,1384,806,
   1612,1262,562,1124,286,572,1144,326,652,1304,646,1292,622,1244,526,1052,
   142,284,568,1136]

private theorem possible (i : Nat) : delay i%1962 ∈ residues := by
  have closed : ∀ r∈residues, r*2%1962∈residues := by decide +kernel
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show delay (i+1)=delay i*2 by
      rw [delay,delay,Nat.pow_succ,← Nat.mul_assoc],Nat.mul_mod]
    exact closed _ ih

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem witness : ∀ r∈residues, 40≤r ∧
    ¬∀ k : Fin 6, Clock.wall r k.val=Clock.wall 0 (k.val+r) := by decide +kernel

private theorem cycles (n m : Nat) (h : 40≤n) :
    Clock.wall 0 (n+1962*m)=Clock.wall 0 n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,Clock.space _ _ (by omega),ih]

theorem different (b e : Bool) (i : Nat) :
    ∃ k : Nat, k≤5 ∧ frame (seed b e) (delay i) (-↑(k+delay i:Nat))≠
      seed b e (-↑(k+delay i:Nat)) := by
  let t := delay i
  obtain ⟨p,v⟩ := witness _ (possible i)
  obtain ⟨k,h⟩ := Classical.not_forall.mp v
  refine ⟨k.val,by omega,?_⟩
  have a := cycles (k.val+t%1962) (t/1962) (by unfold t;omega)
  rw [Nat.add_assoc,Nat.mod_add_div] at a
  rw [frame,show -↑(k.val+delay i:Nat)+↑(delay i)= -(k.val:Int) by omega,
    (seed.starts b e).fixed,(seed.starts b e).west,a,
    Clock.phase (t:=delay i) (u:=delay i%1962) (by omega)]
  exact h

def changed (b e : Bool) (i k : Nat) :=
  frame (seed b e) (delay i) (8-k) ^^ seed b e (8-k)

def index (b e : Bool) (i : Nat) :=
  Odometer.first (changed b e i) (delay i+13)

def ray (b e : Bool) (i : Nat) : Int := 8-index b e i

theorem bound (b e : Bool) (i : Nat) : index b e i≤delay i+13 :=
  (Odometer.first_spec ..).1

theorem edge (b e : Bool) (i : Nat) :
    Rightmost (frame (seed b e) (delay i)) (seed b e) (ray b e i) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed b e i) (delay i+13)
  have e0 (j : Int) (hj : j>ray b e i) :
      frame (seed b e) (delay i) j=seed b e j := by
    by_cases hi : 8<j
    · exact (((seed.armed b e).always (2^i)).east j hi).trans
        ((seed.armed b e).east j hi).symm
    have h := prior (8-j).toNat (by unfold ray index at hj;omega)
    rw [changed,show (8:Int)-↑(8-j).toNat=j by omega] at h
    simpa [Odometer.blank] using h
  refine ⟨?_,e0⟩
  intro eq
  have p : changed b e i (index b e i)=false := by
    unfold ray at eq
    simp [changed,eq]
  have l : index b e i=delay i+13 := last p
  obtain ⟨k,lo,h⟩ := different b e i
  apply h
  by_cases a : k=5
  · rw [show -(↑(k+delay i:Nat):Int)=ray b e i by unfold ray;omega]
    exact eq
  exact e0 _ (by unfold ray;omega)

private theorem back {x y : Row} (hx : East x 0) (hy : East y 0)
    {t : Nat} {r : Int} (h : Rightmost (frame x t) (frame y t) r) :
    Rightmost x y r := by
  have g := hx.reverse hy t (r:=r+1) (fun j l => h.2 _ (by omega))
  refine ⟨?_,fun _ l => g _ (by omega)⟩
  intro e
  apply h.1
  apply same (a:=r) _ t _ (by omega)
  intro k hk
  by_cases c : k=r
  · rwa [c]
  exact g _ (by omega)

theorem jump (b e : Bool) (z : Int) (i : Nat) :
    Rightmost (page b e (z+↑(2^i:Nat))) (page b e z) (ray b e i) := by
  obtain ⟨m,rfl|rfl⟩ : ∃ m : Nat, z=↑m ∨ z= -↑m := ⟨_,Int.natAbs_eq z⟩
  · rw [← Int.natCast_add,page.pos,page.pos,Nat.mul_add,Nat.add_comm,add]
    exact front (edge b e i) _
  apply back (t:=310*m) (page.east b e _) (page.east b e _)
  rw [page.after,page.after,show -(m:Int)+↑(2^i:Nat)+↑m=↑(2^i:Nat) by omega,
    show -(m:Int)+↑m=0 by omega,page.zero,page.pos]
  exact edge b e i

theorem grows (b e : Bool) (i : Nat) : ray b e (i+1)<ray b e i := by
  let x := page b e 0
  let y := page b e ↑(2^i:Nat)
  let z := page b e ↑(2^(i+1):Nat)
  have a : Rightmost y x (ray b e i) := by
    simpa only [Int.zero_add] using jump b e 0 i
  have c : Rightmost z x (ray b e (i+1)) := by
    simpa only [Int.zero_add] using jump b e 0 (i+1)
  have d : Rightmost z y (ray b e i) := by
    unfold z
    rw [Nat.pow_succ,Nat.mul_two,Int.natCast_add]
    exact jump ..
  by_cases lt : ray b e i<ray b e (i+1)
  · exact False.elim (c.1 ((d.2 _ lt).trans (a.2 _ lt)))
  by_cases eq : ray b e i=ray b e (i+1)
  · rw [← eq] at c
    exact False.elim (c.1 ((show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ d.1 a.1))
  omega

theorem far (b e : Bool) (i : Nat) : ray b e i≤6-(i:Int) := by
  induction i with
  | zero =>
    have h := jump b e 0 0
    by_cases hi : ray b e 0>8
    · exact False.elim (h.1 ((page.east _ _ _ _ hi).trans (page.east _ _ _ _ hi).symm))
    by_cases ha : ray b e 0=8
    · rw [ha] at h
      exact False.elim (h.1 ((page.armed _ _ _).enable.trans (page.armed _ _ _).enable.symm))
    by_cases hb : ray b e 0=7
    · rw [hb] at h
      have g (z : Int) : page b e z 7=b := (page.fits b e z).1
      exact False.elim (h.1 ((g _).trans (g _).symm))
    omega
  | succ i ih => have := grows b e i;omega

end Rule30.Rotor.Front.Pair.Compass.Duplex
