import Rule30.ForwardLoomBraidCascadeGate

/-! Ordinary transitions. Site 1 at tick 9 carries the newly computed
first-layer bit. Site 5 at tick 13 carries the second-layer bit. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing.Op (LeftEq readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit)
open Scan (rule110)
open Duplex (twice)

variable {x y : Row} {s f a b c d e : Bool}

theorem Holds.pin (h : Holds x f a b c d e) : x 0=(!e) :=
  (h 0 (by decide)).symm.trans (pinBits _ _ _ _ _ _).1

theorem Holds.set (h : Holds x f a b c d e) (v : Bool) :
    Holds (edit x 0 (!v)) f a b c d v := by
  intro i l
  have g := (pinBits f a b c d e).2 v ⟨i,l⟩
  simp only at g
  rw [g,h i l,edit]
  simp only [show (0:Int)=0+↑i ↔ i=0 by omega]

theorem prepared (l : LeftEq x (instruction s y)) :
    (gate s).Present x ∧ LeftEq (next x) y := by
  have h := readied (safe s) l
  have eq : (gate s).turn x=next x := by
    funext i
    change run x 13 (i+13-23)=run x 13 (-10+i)
    congr 1
    omega
  rwa [eq] at h

theorem localCone {w : Nat} (l : LeftEq x (instruction s y)) (h : Has x 0 15 w) :
    ∃z : Fin 16,Has x (-23) 42 (cone s w z.val) := by
  let tail (i : Nat) := x (0+↑(15:Nat)+i)
  have more := h.append (show Has x (0+↑(15:Nat)) 4 (pack tail 4) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  have cmd : Has x (-23) 23 (gate s).bits := (prepared l).1
  exact ⟨⟨pack tail 4,pack_lt _ _⟩,cmd.append more⟩

theorem turn (l : LeftEq x (instruction s y)) (h : Holds x f a b c d e) :
    run x 9 1=rule110 c d e ∧ run x 13 5=twice a b c d e ∧
      LeftEq (next x) y ∧ Holds (next x) a b c d e s := by
  obtain ⟨z,r⟩ := localCone l h
  obtain ⟨g,p,q⟩ := passes s f a b c d e z
  have one := r.after 9 (m:=16) (by decide) 15 (by decide)
  have two := r.after 13 (m:=16) (by decide) 15 (by decide)
  have t := (r.after 13 (m:=15) (by decide)).replace (by decide) g
  refine ⟨one.symm.trans p,two.symm.trans q,(prepared l).2,?_⟩
  intro i v
  rw [t i v,next,view]
  congr 1
  omega

theorem modified (l : LeftEq x (instruction s y)) (h : Holds x f a b c d e) (v : Bool) :
    let z := edit x 0 (!v)
    run z 9 1=rule110 c d v ∧ run z 13 5=twice a b c d v ∧
      LeftEq (next z) y ∧ Holds (next z) a b c d v s := by
  apply turn _ (h.set v)
  intro i g
  rw [edit,if_neg (by omega)]
  exact l _ g

end Rule30.ForwardLoom.Braid.Cascade
