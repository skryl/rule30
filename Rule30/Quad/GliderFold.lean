import Rule30.Quad.GliderLanding

/-!
A 48-ray instruction writes a literal d XOR q, then uses that exact
literal as the right operand of a Rule 30 gate. The result is the
top bit of a restored carrier. Hence the next instruction accepts
the newly computed result, with the entire lower suffix independent
of the previous carrier bit.
-/
namespace Rule30.Quad.Glider.Courier
open Packet Plan.Packed Ruler

def Below (x y : Row) (j : Int) := ∀ k<j,x k=y k

variable {x y : Row} {j : Int} {p q : Bool}

theorem Below.mono {k : Int} (h : Below x y j) (le : k≤j) : Below x y k :=
  fun i hi => h _ (by omega)

theorem Below.next (h : Below x y j) (e : x j=y j) : Below x y (j+1) := by
  intro k hk
  by_cases a : k=j
  · rwa [a]
  exact h _ (by omega)

theorem Below.tick (h : Below x y j) : Below (frame x 1) (frame y 1) (j-2) := by
  intro k hk
  simp only [frame,run,step]
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

private theorem matching (p q : Bool) (t : Fin 31) :
    agree 2 (evolve (mark p) t.val) (evolve (mark q) t.val)=true := by
  decide +revert +kernel

theorem Port.same (a : Port x j p) (b : Port y j q) (low : Below x y j)
    (t : Nat) (ht : t≤31) : Below (frame x t) (frame y t) j := by
  induction t with
  | zero => rwa [origin,origin]
  | succ t ih =>
    have r := (a.drive (t:=t) (by omega)).replace (Nat.le_refl _)
      (matching p q ⟨t,by omega⟩)
    have eq (i : Nat) (hi : i<2) := (r i hi).symm.trans (b.drive (by omega) i hi)
    have z := eq 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at z
    rw [add,add]
    exact (((ih (by omega)).next z).next (eq 1 (by decide))).tick.mono (by omega)

theorem Port.separate (a : Port x j p) (b : Port y j q) (low : Below x y j) :
    Below (frame x 33) (frame y 33) (j-3) := by
  have r := (a.same b low 31 (by decide)).next (a.land.2.1.trans b.land.2.1.symm)
  rw [show 33=(31+1)+1 by decide,add x (31+1),add x 31,add y (31+1),add y 31]
  exact r.tick.tick.mono (by omega)

structure Op where
  bias : Bool
  block : Bool
  data : Bool
deriving DecidableEq

def Op.eval (g : Op) (q : Bool) := g.bias ^^ (g.block || (g.data ^^ q))

def Op.code (g : Op) : Nat :=
  match g.bias,g.block,g.data with
  | false,false,false => 0x651c13b873ee
  | false,false,true  => 0xa29b4447f9b4
  | false,true,false  => 0x28f0443f89a7
  | false,true,true   => 0xf6d408ed1a86
  | true,false,false  => 0x51ba628dfd3f
  | true,false,true   => 0x83e03de0298e
  | true,true,false   => 0x02aeebca76e4
  | true,true,true    => 0xc76590c0c081

def bundle (b c z : Bool) : Nat :=
  (if b || c then 0x1d67fb833e24 else 0x367fb833e24) |||
    (b.toNat <<< 45) ||| (c.toNat <<< 46) ||| (z.toNat <<< 47)

def At (x : Row) (j : Int) (g : Op) := Has x (j-48) 48 g.code

private theorem opCheck (b c d q : Bool) :
    let g : Op := ⟨b,c,d⟩
    g.code.testBit 47=d ∧
    agree 48 (feed 48 g.code q 32) (bundle b c (d ^^ q))=true := by
  decide +revert +kernel

private theorem bundleCheck (b c z w : Bool) :
    (bundle b c z).testBit 45=b ∧ (bundle b c z).testBit 46=c ∧
    (bundle b c z).testBit 47=z ∧
    agree 46 (update 1 (bundle b c z)) (mark (b ^^ (c || z)))=true ∧
    agree 47 (bundle b c z) (bundle b c w)=true := by
  decide +revert +kernel

variable {g : Op} {b c z : Bool}

theorem At.bit (k : At x j g) : x (j-1)=g.data := by
  rw [show j-1=j-48+↑(47:Nat) by omega]
  exact (k 47 (by decide)).symm.trans (opCheck g.bias g.block g.data false).1

theorem At.written (k : At x j g) (h : Port x j q) :
    Has (frame x 32) (j-48) 48 (bundle g.bias g.block (g.data ^^ q)) := by
  have a : Port x (j-48+↑(48:Nat)) q := by
    rw [show j-48+↑(48:Nat)=j by omega]
    exact h
  exact (a.lower k (by decide)).replace (Nat.le_refl _) (opCheck g.bias g.block g.data q).2

theorem emit (r : Has x j 48 (bundle b c z)) :
    Port (frame x 1) j (b ^^ (c || z)) :=
  (after r 1 (m:=46) (by decide)).replace (Nat.le_refl _) (bundleCheck b c z false).2.2.2.1

theorem At.execute (k : At x j g) (h : Port x j q) :
    Port (frame x 33) (j-48) (g.eval q) := by
  rw [show 33=32+1 by decide,add]
  exact emit (k.written h)

theorem At.gate (k : At x j g) (h : Port x j q) :
    x (j-1)=g.data ∧ frame x 31 (j-1)=g.data ∧
    frame x 32 (j-3)=g.bias ∧ frame x 32 (j-2)=g.block ∧
    frame x 32 (j-1)=(g.data ^^ q) ∧ frame x 33 (j-3)=g.eval q := by
  have a := k.written h
  obtain ⟨e,f,z,_⟩ := bundleCheck g.bias g.block (g.data ^^ q) false
  have o := (k.execute h).bit
  rw [show j-48+45=j-3 by omega] at o
  refine ⟨k.bit,h.land.1.trans k.bit,?_,?_,?_,o⟩
  · rw [show j-3=j-48+↑(45:Nat) by omega]
    exact (a 45 (by decide)).symm.trans e
  · rw [show j-2=j-48+↑(46:Nat) by omega]
    exact (a 46 (by decide)).symm.trans f
  rw [show j-1=j-48+↑(47:Nat) by omega]
  exact (a 47 (by decide)).symm.trans z

/-- Diagnostic. Changing just the written ray supplies a replacement
operand. The resulting marker is a complete input to the next stage. -/
def set (x : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else x i

theorem At.substitute (k : At x j g) (h : Port x j q) (w : Bool) :
    Port (frame (set (frame x 32) (j-1) w) 1) (j-48) (g.bias ^^ (g.block || w)) := by
  apply emit
  have z := bundleCheck g.bias g.block w false
  have low := (k.written h).replace (by decide)
    (bundleCheck g.bias g.block (g.data ^^ q) w).2.2.2.2
  intro i hi
  by_cases e : i=47
  · rw [e,set,if_pos (by omega)]
    exact z.2.2.1
  rw [set,if_neg (by omega)]
  exact low i (by omega)

end Rule30.Quad.Glider.Courier
