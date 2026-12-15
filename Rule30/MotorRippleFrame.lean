import Rule30.MotorEcho

/-!
The late probe inside the growing counter uses repeated operations.
This local lemma takes 33 sites of the reference stock. On the other
row it needs only the first 22. It permits arbitrary cells farther
east, including those changed in earlier operations.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
open Packet (Has agree evolve)
open Plan.Packed (join pack pack_bit pack_lt)
open Rotor.Front.Pair

def bed := 0x7573538d
def code := 0x23538d
def afterHigh := 0x19a9
def afterLow := 0x11a9

def Guard (y : Row) (d : Int) := Has y (d-20) 33 bed

/-- The first differing site of the two rows is d. The reference
row has a one at d by the separate guard condition. -/
def Lead (y x : Row) (d : Int) :=
  (∀ i<d, x i=y i) ∧ x d=false ∧ x (d+1)=true

variable {x y : Row} {d : Int}

theorem stock (i : Fin 33) :
    bed.testBit i.val=Compass.bit (93-20+↑i.val) := by decide +revert +kernel

theorem Guard.high (h : Guard y d) : y d=true := by
  have e := h 20 (by decide)
  rw [show d-20+↑(20:Nat)=d by omega] at e
  exact e.symm

theorem Lead.prefix (l : Lead y x d) (g : Guard y d) :
    Has x (d-20) 22 code := by
  intro i hi
  by_cases small : i<20
  · rw [l.1 _ (by omega),←g i (by omega)]
    exact (show ∀ k : Fin 20, code.testBit k.val=bed.testBit k.val by decide) ⟨i,small⟩
  rcases show i=20 ∨ i=21 by omega with rfl|rfl
  · rw [show d-20+↑(20:Nat)=d by omega,l.2.1];rfl
  rw [show d-20+↑(21:Nat)=d+1 by omega,l.2.2];rfl

theorem expand {n : Nat} (h : Has x (d-20) 22 code) :
    ∃ u : Fin (2^n), Has x (d-20) (22+n) (join 1 22 code u.val) := by
  let v (k : Nat) := x (d-20+↑(22:Nat)+↑k)
  refine ⟨⟨pack v n,pack_lt v _⟩,h.append ?_⟩
  intro k hk
  simp [pack_bit,hk,v]

theorem Guard.out (g : Guard y d) :
    Has (run y 10) (d-10) 13 afterHigh := by
  rw [show d-10=d-20+↑(10:Nat) by omega]
  exact (g.after 10 (m:=13) (by decide)).replace (Nat.le_refl _) (by decide)

theorem Lead.out (l : Lead y x d) (g : Guard y d) :
    Has (run x 10) (d-10) 13 afterLow := by
  let z : Row := fun i => if i<197 then Compass.stock 0 i else x (i+(d-200))
  have b : Compass.Lane .right z 0 197 := by
    refine ⟨by unfold Compass.Aligned; decide,⟨?_,0,by decide,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,?_⟩
    · intro i hi
      change i<5 at hi
      rw [show z (197+↑i)=x (d-20+↑(17+i:Nat)) by
        unfold z;rw [if_neg (by omega)];congr 1;omega,←l.prefix g _ (by omega)]
      exact (show ∀ j : Fin 5, code.testBit (17+j.val)=Compass.Form.right.word.testBit j.val
        by decide +kernel) ⟨i,hi⟩
    intro i hi
    simp [z,hi]
  have h : Compass.Lane .right (Ruler.frame z 10) 10 188 := (b.right 1).1
  have same (i : Int) (lo : 180≤i) : z i=Rotor.Front.shift x (d-200) i := by
    unfold z Rotor.Front.shift
    split
    · rename_i hi
      let k := (i-180).toNat
      have val : 180+↑k=i := by unfold k;omega
      rw [show i+(d-200)=d-20+↑k by omega,l.1 _ (by omega),←g k (by omega),stock ⟨k,by omega⟩,
        Compass.stock]
      exact Compass.bit.same (by dsimp;omega)
    rfl
  intro i hi
  have eq : run z 10 (190+↑i)=run (Rotor.Front.shift x (d-200)) 10 (190+↑i) :=
    light_cone (fun _ _ _ => same _ (by omega))
  rw [show (190:Int)+↑i=180+↑i+↑(10:Nat) by omega,←Ruler.frame,←Ruler.frame,
    Rotor.Front.move,Rotor.Front.shift,show Ruler.frame x 10 (180+↑i+(d-200))=run x 10 (180+↑i+(d-200)+↑(10:Nat)) by rfl,
    show 180+↑i+(d-200)+↑(10:Nat)=d-10+↑i by omega] at eq
  rw [←eq]
  by_cases lo : i<8
  · rw [h.early _ (by omega)]
    exact (show ∀ j : Fin 8, afterLow.testBit j.val=Compass.stock 10 (180+↑j.val)
      by decide +kernel) ⟨i,lo⟩
  rw [show (180:Int)+↑i=188+↑(i-8:Nat) by omega,h.2.1.1 _ (by change i-8<5;omega)]
  exact (show ∀ j : Fin 13, 8≤j.val →
    afterLow.testBit j.val=Compass.Form.right.word.testBit (j.val-8)
    by decide +kernel) ⟨i,hi⟩ (by dsimp;omega)

theorem reconnect (p : ∀ i<d-10, x i=y i)
    (a : Has x (d-10) 13 afterLow) (b : Has y (d-10) 13 afterHigh) :
    Lead y x (d+1) := by
  constructor
  · intro i hi
    by_cases far : i<d-10
    · exact p i far
    let k := (i-(d-10)).toNat
    have e : d-10+↑k=i := by unfold k;omega
    have hk : k<11 := by omega
    rw [←e,←a k (by omega),←b k (by omega)]
    exact (show ∀ v : Fin 11, afterLow.testBit v.val=afterHigh.testBit v.val
      by decide) ⟨k,hk⟩
  rw [show d+1=d-10+↑(11:Nat) by omega,←a 11 (by decide),
      show d-10+↑(11:Nat)+1=d-10+↑(12:Nat) by omega,←a 12 (by decide)]
  decide

theorem Lead.next (l : Lead y x d) (g : Guard y d) :
    Lead (run y 10) (run x 10) (d+1) := by
  apply reconnect _ (l.out g) g.out
  intro i hi
  exact light_cone (fun k _ _ => l.1 k (by omega))

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
