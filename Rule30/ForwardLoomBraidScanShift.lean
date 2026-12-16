import Rule30.ForwardLoomBraidScanGate

/-! Every command is compatible with any subsequent western half-line.
All three storage positions are ordinary physical cells. -/
namespace Rule30.ForwardLoom.Braid.Scan
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has)
open Plan.Packed (join pack pack_bit pack_lt)

def next (x : Row) := view (run x 15) (-9)
def instruction (m : Mode) (s : Bool) := (gate m s).load
def pins (x : Row) (a b c : Bool) := edit (edit (edit x 6 a) 3 b) 0 c

variable {x y : Row} {a b c s : Bool} {m : Mode}

theorem Holds.atCells (h : Holds x a b c) : x 6=a ∧ x 3=b ∧ x 0=c := by
  have g : ∀u v w : Bool,(stored u v w).testBit 6=u ∧ (stored u v w).testBit 3=v ∧
      (stored u v w).testBit 0=w := by decide +kernel
  obtain ⟨i,j,k⟩ := g a b c
  exact ⟨(h 6 (by decide)).symm.trans i,(h 3 (by decide)).symm.trans j,
    (h 0 (by decide)).symm.trans k⟩

theorem Holds.set (h : Holds x a b c) (d p s : Bool) : Holds (pins x d p s) d p s := by
  have g : ∀a b c u v w : Bool,∀i : Fin 7,
      (stored a b c).testBit i.val=if i.val=0 then c else if i.val=3 then b else
        if i.val=6 then a else (stored u v w).testBit i.val := by decide +kernel
  intro i l
  have e := g d p s a b c ⟨i,l⟩
  simp only at e
  rw [e,h i l,pins,edit,edit,edit]
  simp only [show (0:Int)=0+↑i ↔ i=0 by omega,show (3:Int)=0+↑i ↔ i=3 by omega,
    show (6:Int)=0+↑i ↔ i=6 by omega]

theorem turn : (gate m s).turn x=next x := by
  funext i
  change run x 15 (i+15-24)=run x 15 (-9+i)
  congr 1
  omega

theorem prepared (l : LeftEq x (instruction m s y)) :
    (gate m s).Present x ∧ LeftEq (next x) y := by
  have g := readied (safe m s) l
  rwa [turn] at g

theorem guard (l : LeftEq x (instruction m s y)) :
    Has (run x 12) (-12) 6 (guardWord m s) := by
  let tail (i : Nat) := x (0+i)
  have cmd : Has x (-24) 24 (gate m s).bits := (prepared l).1
  have full := cmd.append (show Has x (-24+↑(24:Nat)) 6 (pack tail 6) by
    intro i f
    simp [tail,pack_bit,f])
  exact (full.after 12 (m:=6) (by decide)).replace (by decide)
    (boundary m s ⟨pack tail 6,pack_lt _ _⟩)

theorem output (l : LeftEq x (instruction .scan s y)) (h : Holds x a b c) :
    run x 11 (-1)=rule110 a b c := by
  let tail (i : Nat) := x (0+↑(7:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(7:Nat)) 4 (pack tail 4) by
    intro i f
    simp only [tail,pack_bit,f,decide_true,Bool.true_and])
  have cmd : Has x (-24) 24 (gate .scan s).bits := (prepared l).1
  have full := cmd.append more
  have e := full.after 11 (m:=13) (by decide) 12 (by decide)
  exact e.symm.trans (emits s a b c ⟨pack tail 4,pack_lt _ _⟩)

theorem regenerate (l : LeftEq x (instruction m s y)) (h : Holds x a b c) :
    LeftEq (next x) y ∧ Holds (next x) (high m a b c) (low m a b c) s := by
  obtain ⟨cmd,k⟩ := prepared l
  refine ⟨k,?_⟩
  rw [←turn (m:=m) (s:=s)]
  exact Relay.act (k:=6) cmd h (by change 7+2*15≤24+(7+6);decide) (passes _ _ _ _ _)

theorem shifted (l : LeftEq x (instruction .scan s y)) (h : Holds x a b c) :
    run x 11 (-1)=rule110 a b c ∧ run x 15 (-3)=b ∧
      run x 15 (-6)=c ∧ run x 15 (-9)=s :=
  ⟨output l h,(regenerate l h).2.atCells⟩

theorem changed (l : LeftEq x (instruction .scan s y)) (h : Holds x a b c)
    (u v w : Bool) : run (pins x u v w) 11 (-1)=rule110 u v w ∧
      LeftEq (next (pins x u v w)) y ∧ Holds (next (pins x u v w)) v w s := by
  have g : LeftEq (pins x u v w) (instruction .scan s y) := by
    intro i f
    rw [pins,edit,edit,edit,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact l _ f
  exact ⟨output g (h.set u v w),regenerate g (h.set u v w)⟩

theorem fed (l : LeftEq x (instruction .feed s y)) (h : Holds x a b c) :
    run x 15 (-3)=rule110 a b c ∧ run x 15 (-6)=c ∧ run x 15 (-9)=s :=
  (regenerate l h).2.atCells

end Rule30.ForwardLoom.Braid.Scan
