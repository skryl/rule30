import Rule30.ForwardLoomB75DiagonalGate

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! A finite light cone for the three live admissions.
At time 662 the common period-101 strip is known from the launch,
whereas the upper 13,226 cells depend only on the initial phase,
the finite eastern input and a fixed launch key. -/

open Rule30.Rotor.Front.Pair.Compass (stock)
open Rule30.Plan.Packed (join_left join_right)
open Rule30.HiddenTile.Holly.Home (cold zeros)

def panel : Nat → Nat
  | 0 => 0x1d6951d5cd4e3678b2e866f0a5
  | n+1 => join 1 (101*2^n) (panel n) (panel n)

def lowerWord := join 1 11401 (panel 7) Apex.patch
def upperWord (z : Nat) := evolve (join 1 1280 0 (evolve (join 1 27 key z) 22)) 640
def seed (z : Nat) := join 1 11465 lowerWord (upperWord z)

theorem stockBit (n j : Nat) (l : j<101*2^n) :
    (panel n).testBit j=stock 90 (-11465+↑j) := by
  induction n generalizing j with
  | zero =>
    exact (by decide +kernel : ∀i : Fin 101,(panel 0).testBit i.val=
      stock 90 (-11465+↑i.val)) ⟨j,l⟩
  | succ n ih =>
    rw [panel]
    by_cases r : j<101*2^n
    · simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,ih _ r] using
        (join_left (L:=1) (j:=0) (x:=panel n) (y:=panel n) (by decide) r)
    have a := join_right (L:=1) (j:=0) (i:=j) (x:=panel n) (y:=panel n)
      (Nat.le_of_not_lt r)
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at a
    rw [Nat.pow_succ] at l
    rw [a,ih _ (by omega),stock,stock]
    apply Rotor.Front.Pair.Compass.bit.same
    omega

variable {x y : Row} {i : Nibble} {z : Nat}

theorem lower (g : Ready x (issue y) i) :
    Has (start x) (-11465) 11465 lowerWord := by
  have a := (launch (y:=plate.arm plan west 1081 y) g).1
  have b (k : Int) (l : -11465≤k) (q : k<0) : start x k=west k := by
    rw [a _ q,Receiver.arm,if_neg]
    change ¬(k<(-11465:Int)-2)
    omega
  have w : Has (start x) (-11465) 11401 (panel 7) := by
    intro j l
    rw [b _ (by omega) (by omega),west,if_pos (by omega)]
    exact stockBit _ _ (by omega)
  have p : Has (start x) (-11465+↑(11401:Nat)) 64 Apex.patch := by
    intro j l
    rw [b _ (by omega) (by omega),west,if_neg (by omega)]
    congr 1;omega
  exact w.append p

theorem upper (g : Ready x (issue y) i) (h : Has x 0 13243 z) :
    Has (start x) 0 13226 (upperWord z) := by
  have m : Has x (-27) 27 key := by
    intro k l
    rw [g.base _ (by omega),issue,route,load,feed,if_neg (by omega)]
    congr 1;omega
  have q : Has x (-27+↑(27:Nat)) 13243 z := by simpa using h
  have k := (m.append q).after (m:=13226) 22 (by decide)
  let v := view (run x 22) (-5)
  have p : Has v (-1280+↑(1280:Nat)) 13226 (evolve (join 1 27 key z) 22) := by
    intro j l
    rw [k _ l]
    unfold v
    rw [view]
    congr 1;omega
  have prev := stage (y:=cold (plate.arm plan west 1081 y)) g
  have a := ((zeros prev.base).append p).after (m:=13226) 640 (by decide)
  intro j l
  rw [upperWord,a _ l,Fir.view_run,←run_add,start,view,view]
  congr 1 <;> omega

theorem cone (g : Ready x (issue y) i) (h : Has x 0 13243 z) :
    Has (start x) (-11465) 24691 (seed z) := by
  have k : Has (start x) (-11465+↑(11465:Nat)) 13226 (upperWord z) := by
    simpa using upper g h
  exact (lower g).append k

def probe (z u : Nat) := (evolve (seed z) (12310+u)).testBit 0

theorem atProbe (g : Ready x (issue y) i) (h : Has x 0 13243 z)
    {u : Nat} (l : u≤35) : bit x u=probe z u := by
  have a := (cone g h).after (m:=1) (12310+u) (by omega)
  rw [bit,probe,a 0 (by decide),start,Fir.view_run,view,←run_add]
  congr 1 <;> omega

end Rule30.ForwardLoom.B75.Diagonal
