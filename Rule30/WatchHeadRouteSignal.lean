import Rule30.WatchHeadRouteCommon

/-!
The gate includes a physical NAND at tick five. Replacing only
this one cell on a diagnostic copy can choose either early write
at every target distance of at least 17. The construction itself
uses no intervention.
-/
namespace Rule30.HeadRoute
open Ruler (frame add same)
open HeadContact (probe)
open Packet (Has agree evolve)
open Plan.Packed (join)

private structure Low (x : Row) (j : Int) (u : Nat) : Prop where
  blank : ∀ i<j, x i=false
  bits : Has x j 15 u

private def shiftWord (w t : Nat) := evolve (join 1 (2*t) 0 w) t

private theorem left {x y : Row} (t : Nat) (k : Int)
    (h : ∀ i, k≤i → i≤k+2*↑t → x i=y i) :
    frame x t k=frame y t k :=
  light_cone (fun i l r => h i (by omega) (by omega))

private theorem Low.shift {x : Row} {j : Int} {u : Nat} (h : Low x j u) (t : Nat) :
    Low (frame x t) (j-2*↑t) (shiftWord u t) := by
  constructor
  · intro i hi
    have z (s : Nat) (r : Int) : run (fun _ => false) s r=false := by
      induction s generalizing r with
      | zero => rfl
      | succ s ih => rw [run,step,ih,ih,ih];rfl
    exact (left t i (y:=fun _ => false) (fun k _ l => h.blank k (by omega))).trans (z _ _)
  have z : Has x (j-2*↑t) (2*t) 0 := by
    intro i hi
    rw [h.blank _ (by omega)]
    simp
  have b := h.bits
  rw [←show j-2*↑t+↑(2*t:Nat)=j by omega] at b
  have k := (z.append b).after t (m:=15) (by omega)
  intro i hi
  rw [frame,show j-2*↑t+↑i+↑t=j-2*↑t+↑t+↑i by omega]
  exact k i hi

private theorem Low.same {x y : Row} {j : Int} {u v : Nat}
    (h : Low x j u) (p : Low y j v) (q : agree 15 u v=true)
    (k : Int) (l : k<j+15) : x k=y k := by
  by_cases a : k<j
  · rw [h.blank k a,p.blank k a]
  have e := h.bits.replace (Nat.le_refl _) q (k-j).toNat (by omega)
  rw [p.bits _ (by omega),show j+↑(k-j).toNat=k by omega] at e
  exact e.symm

/-- A replacement is used only to test the dependency of a write
on this cell. Coordinates are rays in the frame advancing right. -/
def replace (y : Row) (u : Bool) : Row := fun j => if j= -7 then u else y j

private def patch (a b u : Bool) := replace (frame (command a b) 5) u

private def packed (a b : Bool) := 1+2*a.toNat+4*b.toNat

private theorem start (a b : Bool) : Low (command a b) 0 (packed a b) := by
  refine ⟨fun i h => (fields a b).2.2.2 _ (.inl h),?_⟩
  have k : ∀ a b : Bool, ∀ i : Fin 15,
      (packed a b).testBit i.val=command a b (0+↑i.val) := by decide +kernel
  exact fun i hi => k a b ⟨i,hi⟩

private def data (a b u : Bool) : Nat :=
  (if a then (if b then 0x1213 else 0xb73)
   else (if b then 0x1b73 else 0x773)) + 8*u.toNat

private theorem bits : ∀ a b u : Bool, ∀ i : Fin 15,
    (data a b u).testBit i.val =
      if i.val=3 then u else (shiftWord (packed a b) 5).testBit i.val := by
  decide +kernel

private theorem block (a b u : Bool) : Low (patch a b u) (-10) (data a b u) := by
  have h := (start a b).shift 5
  change Low _ (-10) _ at h
  constructor
  · intro j l
    rw [patch,replace,if_neg (by omega),h.blank _ l]
  intro i hi
  have e := bits a b u ⟨i,hi⟩
  rw [patch,replace]
  change (data a b u).testBit i=(if i=3 then u else (shiftWord (packed a b) 5).testBit i) at e
  rw [e,h.bits _ hi]
  split <;> split <;> first | rfl | omega

private theorem coincide (a b u : Bool) (j : Int) (h : j< -17) :
    frame (patch a b u) 11 j=frame (command (!u) (!u)) 16 j := by
  have k : ∀ a b u : Bool,
      agree 15 (shiftWord (data a b u) 11) (shiftWord (packed (!u) (!u)) 16)=true := by
    decide +kernel
  have r := (block a b u).shift 11
  have v := (start (!u) (!u)).shift 16
  change Low _ (-32) _ at r v
  exact r.same v (k a b u) j (by omega)

private theorem response (a b u : Bool) (d : Nat) (far : 17≤d) :
    frame (patch a b u) (writeAt d-5) (-↑d)=(!u) := by
  obtain ⟨m,_,bound⟩ := short d
  by_cases e : 16≤writeAt d
  · have z := early (!u) (!u) d (by omega)
    rw [show writeAt d=16+(writeAt d-16) by omega,add,Bool.and_self] at z
    rw [show writeAt d-5=11+(writeAt d-16) by omega,add]
    exact (left (writeAt d-16) (-↑d)
      (fun j _ l => coincide a b u j (by omega))).trans z
  have check : ∀ a b u : Bool, ∀ d : Fin 32, 17≤d.val → writeAt d.val<16 →
      (shiftWord (data a b u) (writeAt d.val-5)).testBit (2*writeAt d.val-d.val)=(!u) := by
    decide +kernel
  have z := ((block a b u).shift (writeAt d-5)).bits (2*writeAt d-d) bound
  rw [show -10-2*↑(writeAt d-5:Nat)+↑(2*writeAt d-d:Nat)= -↑d by omega] at z
  exact z.symm.trans (check a b u ⟨d,by omega⟩ far (by change writeAt d<16;omega))

variable {a b : Bool} {x : Row} {i : Nat}

/-- At tick 5 the physical cell on ray −7, at site −2, holds NAND. -/
theorem Loaded.nand (h : Loaded a b i x) (far : 17≤gap i) :
    frame x 5 (-7)=(!(a && b)) := by
  have e := ((start a b).shift 5).bits 3 (by decide)
  rw [show (0:Int)-2*↑(5:Nat)+↑(3:Nat)= -7 by decide] at e
  have t : ∀ a b : Bool, (shiftWord (packed a b) 5).testBit 3=(!(a && b)) := by
    decide +kernel
  rw [same (a:=(-7)) (fun k g => h k (by unfold ray;omega)) _ _ (by decide),←e,t]

/-- Replace just that NAND cell at tick 5 on a diagnostic copy. At
the short write time the old bit is toggled exactly when the chosen
value is zero. All controls and all deeper payloads are unrestricted. -/
theorem Loaded.selectWrite (h : Loaded a b i x) (far : 17≤gap i) (u : Bool) :
    frame (replace (frame x 5) u) (writeAt (gap i)-5) (ray i)=
      (x (ray i) ^^ (!u)) := by
  have g : ∀ j>ray i, replace (frame x 5) u j=patch a b u j := by
    intro j hj
    rw [patch,replace,replace,same (a:=ray i+1) (fun k l => h k (by omega)) _ j (by omega)]
  have z : patch a b u (ray i)=false := (block a b u).blank _ (by unfold ray;omega)
  have f : replace (frame x 5) u (ray i)=x (ray i) := by
    rw [replace,if_neg (by unfold ray;omega),h.compare,
      ((start a b).shift 5).blank _ (by unfold ray;omega)]
    simp
  rw [change g,f,z,Bool.xor_false,ray,response _ _ _ _ far]

/-- In the autonomous run the NAND cell controls the early write
and that write is recovered at the following launch. -/
theorem Loaded.link (h : Loaded a b i x) (far : 17≤gap i) :
    let u := frame x 5 (-7)
    let y := frame x (writeAt (gap i)) (ray i)
    u=(!(a && b)) ∧ y=(x (ray i) ^^ (!u)) ∧
    probe (frame x (spacing i)) 0 (gap i)=y := by
  have e := h.selectWrite far (frame x 5 (-7))
  have k : replace (frame x 5) (frame x 5 (-7))=frame x 5 := by
    funext j
    rw [replace]
    split
    · congr 1;omega
    rfl
  have z := (short (gap i)).1
  rw [k,←add,Nat.add_sub_of_le (by omega)] at e
  exact ⟨h.nand far,e,h.cycle.2.1⟩

end Rule30.HeadRoute
