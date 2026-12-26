import Rule30.SuccinctWestCubeRoll

/-! Carry every checked lane on its own physical orbit, without
a western assumption or any changes during the run. -/
namespace Rule30.Succinct.West.Wave.Cube.Roll
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4300000

def At (x : Row) (o : Int) (s z j : Nat) :=
  (∀i : Nat,i<23 → bit 256 z i j=x (o+↑i)) ∧
  (∀i : Nat,x (o+23+↑i)=pattern 4 28 ↑(9*s+i:Nat))

def roll (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => update 256 (roll x n)

variable {x : Row} {o : Int} {s z j : Nat}

theorem moving (h : ∀i : Nat,i<39 → bit 256 z i j=x (o+↑i)) (t i : Nat)
    (l : i+2*t<39) : bit 256 (roll z t) i j=run x t (o+↑t+↑i) := by
  induction t generalizing i with
  | zero =>
    rw [roll,Rule30.run,show o+↑(0:Nat)+↑i=o+↑i by omega]
    exact h _ (by omega)
  | succ t ih =>
    rw [roll,update_bit,Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show o+↑(t+1:Nat)+↑i-1=o+↑t+↑i by omega,
      show o+↑t+↑(i+1:Nat)=o+↑(t+1:Nat)+↑i by omega,
      show o+↑t+↑(i+2:Nat)=o+↑(t+1:Nat)+↑i+1 by omega]

theorem tailBit (k n i : Nat) (b : j<256) (l : i<n) :
    bit 256 (tail k n) i j=pattern 4 28 ↑(9*k+i:Nat) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : i<n
    · rw [tail,join_left b a,ih a]
    rw [show i=n by omega,tail,join_right (by omega),Nat.sub_self]
    split
    · next h => rw [h];simp [bit,b]
    next h => rw [Bool.eq_false_iff.mpr h];simp [bit]

theorem pass (h : At x o s z j) (i : Nat) :
    run x 8 (o+8+23+↑i)=pattern 4 28 ↑(9*(s+1)+i:Nat) := by
  let p : Int := 28+9*↑s-(o+23)
  have a (k : Int) (l : o+23≤k) : x k=pattern 4 p k := by
    have q := h.2 (k-(o+23)).toNat
    rw [show o+23+↑(k-(o+23)).toNat=k by omega] at q
    rw [q,pattern,pattern,show 28+↑(9*s+(k-(o+23)).toNat:Nat)=p+k by unfold p;omega]
  have b : run x 8 (o+8+23+↑i)=run (pattern 4 p) 8 (o+8+23+↑i) :=
    light_cone fun k l _ => a k (by omega)
  have r := Packet.drift p 1
  rw [b,r,pattern,pattern,show p+↑(1:Nat)+(o+8+23+↑i)=
    28+↑(9*(s+1)+i:Nat) by unfold p;omega]

theorem keep (a i : Nat) (l : i<23) (b : j<256) :
    bit 256 (clip a) i j=bit 256 a i j := by
  rw [clip,bit,Nat.testBit_and,ones_bit,decide_eq_true (by omega),Bool.and_true]
  rfl

theorem step (h : At x o s z j) (b : j<256) :
    At (run x 8) (o+8) (s+1) (turn s z) j := by
  have a (i : Nat) (li : i<39) : bit 256 (join 256 23 z (tail s 16)) i j=x (o+↑i) := by
    by_cases e : i<23
    · rw [join_left b e]
      exact h.1 i e
    rw [join_right (by omega),tailBit _ _ _ b (by omega),
      show o+↑i=o+23+↑(i-23:Nat) by omega,h.2]
  refine ⟨fun i l => ?_,pass h⟩
  rw [turn,keep _ _ l b]
  exact moving a 8 i (by omega)

theorem sweep (h : At x o 0 z j) (b : j<256) (n : Nat) :
    At (run x (8*n)) (o+↑(8*n:Nat)) n (wind z n) j := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,wind] using h
  | succ n ih =>
    have q := step ih b
    rw [←run_add,show o+↑(8*n:Nat)+8=o+↑(8*(n+1):Nat) by omega,
      show 8*n+8=8*(n+1) by omega] at q
    exact q

theorem lap (h : At x o 0 z j) (b : j<256) :
    At (run x 536) (o+536) 0 (wind z 67) j := by
  have q := sweep h b 67
  refine ⟨q.1,fun i => (q.2 i).trans ?_⟩
  unfold pattern
  change Barrier.blue.testBit (((28+↑(9*67+i:Nat):Int)%67).toNat)=
    Barrier.blue.testBit (((28+↑(9*0+i:Nat):Int)%67).toNat)
  congr 2
  omega

end Rule30.Succinct.West.Wave.Cube.Roll
