import Rule30.Quad.GliderTableProgram

/-!
The first two candidate entries of any nonempty program are
independent initial bits. The proof also gives this independence
at every later instruction boundary, including for a new input
that selects a different answer.
-/
namespace Rule30.Quad.Glider.Table
open Packet Ruler
open Courier (Below)

variable {x y : Row} {j : Int} {a b c d q : Bool} {gs : Program}

theorem Stable.invert {p t : Nat} (h : Stable x j p t) (g : Stable y j p t)
    (a : Below (frame x t) (frame y t) j) : Below x y j := by
  induction t with
  | zero => rwa [origin,origin] at a
  | succ t ih =>
    rw [add,add] at a
    have eq (i : Nat) (hi : i<2) := (h t (by omega) i hi).symm.trans (g t (by omega) i hi)
    exact ih (fun i hi => h i (by omega)) (fun i hi => g i (by omega))
      (a.back (by simpa using eq 0 (by decide)) (eq 1 (by decide)))

theorem placement (j : Int) (y : Row) (a b c d : Bool) :
    Below (place j (table a b) y) (place j (table c d) y) j := by
  have k (u v : Bool) : Stable (place j (table u v) y) j 0 2114 := by
    obtain ⟨h,p⟩ := installed j (table u v) y
    exact (cross (a:=u) (b:=v) h p).1
  apply (k a b).invert (k c d)
  intro i hi
  exact (Courier.rewind_low _ _ _ _ _ hi).trans (Courier.rewind_low _ _ _ _ _ hi).symm

theorem Machine.load (h : Machine x j q ((a,b)::gs)) (c d : Bool) :
    Machine (put x (j-2753) c d) j q ((c,d)::gs) := by
  have p : Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact h.port
  refine ⟨by simpa only [Int.sub_add_cancel] using p.keep c d,?_⟩
  let k := j-2753
  let u := place (j-5506) track (compile (j-5506) gs)
  have t : Stored (compile j ((c,d)::gs)) k c d := (installed k (table c d) u).1
  intro i hi
  by_cases small : i<k
  · rw [(putBits ..).2.2 _ (by unfold k at small;omega) (by unfold k at small;omega)]
    exact (h.ready _ hi).trans (placement k u a b c d i small)
  have fit : (i-k).toNat<2753 := by unfold k at *;omega
  have eq := ((h.cell.load c d) _ fit).symm.trans (t _ fit)
  rw [show k+↑(i-k).toNat=i by omega] at eq
  exact eq

def seed (gs : Program) (q : Bool) : Row := fun i =>
  if i<0 then compile 0 gs i
  else if i<42 then (mark q).testBit i.toNat else false

theorem initial (gs : Program) (q : Bool) : Machine (seed gs q) 0 q gs := by
  constructor
  · intro i hi
    have fit : span q≤42 := by cases q <;> decide
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro i hi
  rw [seed,if_pos hi]

theorem independent (gs : Program) (q a b : Bool) :
    let x := seed ((a,b)::gs) q
    x (-65)=a ∧ x (-18)=b ∧
      ∀ i,i≠ -65 → i≠ -18 → x i=seed ((false,false)::gs) q i := by
  have h := initial ((a,b)::gs) q
  have z := h.load false false
  obtain ⟨l,r,_⟩ := h.cell.bits
  refine ⟨l,r,?_⟩
  intro i lo hi
  by_cases neg : i<0
  · rw [←(putBits (seed ((a,b)::gs) q) (0-2753) false false).2.2 i (by omega) (by omega)]
    exact (z.ready i neg).trans ((initial ((false,false)::gs) q).ready i neg).symm
  rw [seed,seed,if_neg neg,if_neg neg]

theorem release (gs : Program) (q : Bool) :
    Loop (frame (seed gs q) (4228*gs.length)) (0-5506*↑gs.length) (fold q gs) :=
  (initial gs q).finish

theorem skipped {n : Nat} (even : n%2=0) : skip alternating n=alternating := by
  funext i
  rw [skip,alternating,alternating,show (n+i)%2=i%2 by omega]

theorem leftCoherent {n : Nat} (h : Loop (frame x (4228*n)) (0-5506*↑n) q) :
    ∀ i : Int, i < -2753*↑(4230*n:Nat) → x i=left i := by
  have z := h.tape.rewind
  rw [show (0:Int)-5506*↑n-2753*↑(4228*n:Nat)=0-2753*↑(4230*n:Nat) by omega,
    skipped (n:=4228*n) (by omega)] at z
  have a : Tape left 0 0 alternating := Tape.of_road (by intro i _;rw [Int.sub_zero];rfl)
  have b := a.jump (4230*n)
  rw [skipped (n:=4230*n) (by omega)] at b
  have u := z.align (s:=0+2*(4230*n)) (by omega)
  intro i hi
  exact (u.read i (by omega)).trans (b.read i (by omega)).symm

theorem tails (gs : Program) (q : Bool) (i : Int) :
    (i < -2753*↑(4230*gs.length:Nat) → seed gs q i=left i) ∧
    (42≤i → seed gs q i=false) := by
  refine ⟨leftCoherent (release gs q) i,?_⟩
  intro hi
  rw [seed,if_neg (by omega),if_neg (by omega)]

end Rule30.Quad.Glider.Table
