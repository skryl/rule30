import Rule30.SuccinctWestCubeRollRun

/-! The eastern supply is unchanged if extra input sites are placed
west of the 23-ray packet. Let the checked width include those sites.
At each section the columns to the east come from the moving supply,
and there is no assumption at all on the western continuation. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000

def View (w : Nat) (x : Row) (p : Int) (s z j : Nat) :=
  (∀i : Nat,i<w → bit 256 z i j=x (p+↑i)) ∧
  (∀i : Nat,x (p+↑w+↑i)=pattern 4 28 ↑(9*s+i:Nat))

def turn (w s z : Nat) :=
  Roll.four (Roll.four (join 256 w z (Roll.tail s 16))) &&& ones (256*w)
def wind (w z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => turn w i (wind w z i)
def rounds (w z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => match wind w z 67 with
    | 0 => rounds w 0 i
    | a+1 => rounds w (a+1) i

variable {w : Nat} {x : Row} {p : Int} {s z j : Nat}

theorem ray (h : ∀i : Nat,i<w → bit 256 z i j=x (p+↑i)) (t i : Nat)
    (l : i+2*t<w) : bit 256 (Roll.roll z t) i j=run x t (p+↑t+↑i) := by
  induction t generalizing i with
  | zero =>
    rw [Roll.roll,Rule30.run,show p+↑(0:Nat)+↑i=p+↑i by omega]
    exact h _ (by omega)
  | succ t ih =>
    rw [Roll.roll,update_bit,Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show p+↑(t+1:Nat)+↑i-1=p+↑t+↑i by omega,
      show p+↑t+↑(i+1:Nat)=p+↑(t+1:Nat)+↑i by omega,
      show p+↑t+↑(i+2:Nat)=p+↑(t+1:Nat)+↑i+1 by omega]

theorem supply (h : View w x p s z j) (i : Nat) :
    run x 8 (p+8+↑w+↑i)=pattern 4 28 ↑(9*(s+1)+i:Nat) := by
  let q : Int := 28+9*↑s-(p+↑w)
  have a (k : Int) (l : p+↑w≤k) : x k=pattern 4 q k := by
    have u := h.2 (k-(p+↑w)).toNat
    rw [show p+↑w+↑(k-(p+↑w)).toNat=k by omega] at u
    rw [u,pattern,pattern,show 28+↑(9*s+(k-(p+↑w)).toNat:Nat)=q+k by unfold q;omega]
  have b : run x 8 (p+8+↑w+↑i)=run (pattern 4 q) 8 (p+8+↑w+↑i) :=
    light_cone fun k l _ => a k (by omega)
  have g := Packet.drift q 1
  rw [b,g,pattern,pattern,show q+↑(1:Nat)+(p+8+↑w+↑i)=
    28+↑(9*(s+1)+i:Nat) by unfold q;omega]

theorem step (h : View w x p s z j) (b : j<256) :
    View w (run x 8) (p+8) (s+1) (turn w s z) j := by
  have a (i : Nat) (li : i<w+16) : bit 256 (join 256 w z (Roll.tail s 16)) i j=x (p+↑i) := by
    by_cases l : i<w
    · rw [join_left b l]
      exact h.1 i l
    rw [join_right (by omega),Roll.tailBit _ _ _ b (by omega),
      show p+↑i=p+↑w+↑(i-w:Nat) by omega,h.2]
  refine ⟨fun i l => ?_,supply h⟩
  rw [turn,bit,Nat.testBit_and,ones_bit,decide_eq_true (by omega),Bool.and_true]
  exact ray a 8 i (by omega)

theorem sweep (h : View w x p 0 z j) (b : j<256) (n : Nat) :
    View w (run x (8*n)) (p+↑(8*n:Nat)) n (wind w z n) j := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,wind] using h
  | succ n ih =>
    have q := step ih b
    rw [←run_add,show p+↑(8*n:Nat)+8=p+↑(8*(n+1):Nat) by omega,
      show 8*n+8=8*(n+1) by omega] at q
    exact q

theorem lap (h : View w x p 0 z j) (b : j<256) :
    View w (run x 536) (p+536) 0 (wind w z 67) j := by
  have q := sweep h b 67
  refine ⟨q.1,fun i => (q.2 i).trans ?_⟩
  unfold pattern
  change Barrier.blue.testBit (((28+↑(9*67+i:Nat):Int)%67).toNat)=
    Barrier.blue.testBit (((28+↑(9*0+i:Nat):Int)%67).toNat)
  congr 2
  omega

theorem spin (h : View w x p 0 z j) (b : j<256) (n : Nat) :
    View w (run x (536*n)) (p+↑(536*n:Nat)) 0 (rounds w z n) j := by
  induction n generalizing x p z with
  | zero => simpa only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,rounds] using h
  | succ n ih =>
    have a : rounds w z (n+1)=rounds w (wind w z 67) n := by
      rw [rounds]
      cases wind w z 67 <;> rfl
    have q := ih (lap h b)
    rw [←run_add,show p+536+↑(536*n:Nat)=p+↑(536*(n+1):Nat) by omega,
      show 536+536*n=536*(n+1) by omega,←a] at q
    exact q

end Rule30.Succinct.West.Wave.Cube.Counter
