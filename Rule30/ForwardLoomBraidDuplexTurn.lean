import Rule30.ForwardLoomBraidDuplexGate

/-! The two outputs share site 8. The shift is nine cells west in
twelve ticks. All eastern cells from site 15 onwards are free. -/
namespace Rule30.ForwardLoom.Braid.Duplex
open Routing.Op (LeftEq readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit)
open Scan (rule110)

variable {x y : Row} {s a b c d e : Bool}

theorem Holds.pin (h : Holds x a b c d e) : x 0=e :=
  (h 0 (by decide)).symm.trans (pinBits _ _ _ _ _).1

theorem Holds.set (h : Holds x a b c d e) (v : Bool) :
    Holds (edit x 0 v) a b c d v := by
  intro i l
  have g := (pinBits a b c d e).2 v ⟨i,l⟩
  simp only at g
  rw [g,h i l,edit]
  simp only [show (0:Int)=0+↑i ↔ i=0 by omega]

theorem prepared (l : LeftEq x (instruction s y)) :
    (gate s).Present x ∧ LeftEq (next x) y := by
  have h := readied (safe s) l
  have eq : (gate s).turn x=next x := by
    funext i
    change run x 12 (i+12-21)=run x 12 (-9+i)
    congr 1
    omega
  rwa [eq] at h

theorem localCone (l : LeftEq x (instruction s y)) (h : Holds x a b c d e) :
    ∃z : Fin 8,Has x (-21) 39 (cone s a b c d e z.val) := by
  let tail (i : Nat) := x (0+↑(15:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(15:Nat)) 3 (pack tail 3) by
    intro i f
    simp only [tail,pack_bit,f,decide_true,Bool.true_and])
  have cmd : Has x (-21) 21 (gate s).bits := (prepared l).1
  exact ⟨⟨pack tail 3,pack_lt _ _⟩,cmd.append more⟩

theorem turn (l : LeftEq x (instruction s y)) (h : Holds x a b c d e) :
    run x 2 8=(!rule110 b c d) ∧ run x 9 8=(!twice a b c d e) ∧
      LeftEq (next x) y ∧ Holds (next x) b c d e s := by
  obtain ⟨z,r⟩ := localCone l h
  obtain ⟨g,p,q⟩ := passes s a b c d e z
  have f := r.after 2 (m:=28) (by decide) 27 (by decide)
  have u := r.after 9 (m:=21) (by decide) 20 (by decide)
  have t := (r.after 12 (m:=15) (by decide)).replace (by decide) g
  refine ⟨f.symm.trans p,u.symm.trans q,(prepared l).2,?_⟩
  intro i v
  rw [t i v,next,view]
  congr 1
  omega

theorem modified (l : LeftEq x (instruction s y)) (h : Holds x a b c d e) (v : Bool) :
    let z := edit x 0 v
    run z 2 8=(!rule110 b c d) ∧ run z 9 8=(!twice a b c d v) ∧
      LeftEq (next z) y ∧ Holds (next z) b c d v s := by
  apply turn _ (h.set v)
  intro i f
  rw [edit,if_neg (by omega)]
  exact l _ f

end Rule30.ForwardLoom.Braid.Duplex
