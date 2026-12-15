import Rule30.TwoDuplexSource

/-! A bit-packed implementation of the mixed loader. Each inverse
column costs eight shifts and Boolean operations on a 17-bit cone.
No future decision, including the first zero test, enters the loader. -/
namespace Rule30.Two.Duplex
open Ruler Rotor.Front.Pair.Compass.DoubleTape
open Direction.Cascade (aim)
open Packet (evolve Has)

def inverse (w z : Nat) : Nat → Nat
  | 0 => w
  | n+1 =>
    let p := inverse w (z/2) n
    let b := z.testBit 0 ^^ (evolve (2*p &&& 131071) 8).testBit 0
    2*p+b.toNat

def packed : List Nat → Nat
  | [] => 0
  | w::ws => inverse w (packed ws) (16*ws.length)

private theorem cut (p : Nat) (i : Nat) (l : i<17) :
    (p &&& 131071).testBit i=p.testBit i := by
  rw [show 131071=2^17-1 by decide,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true l,Bool.and_true]

private theorem corrected (x : Row) (j : Int) (p : Nat) (h : Has x (j+1) 16 p) :
    (evolve (2*p &&& 131071) 8).testBit 0=(x j ^^ frame x 8 j) := by
  have a : Has (attach x x j false) j 17 (2*p &&& 131071) := by
    intro i l
    rw [cut _ _ l]
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero,Nat.testBit_zero,attach,if_neg (by omega),
        if_pos rfl,decide_eq_false (by omega)]
    | succ i =>
      rw [Nat.testBit_succ,show 2*p/2=p by omega,h i (by omega),attach,if_pos (by omega),
        show j+↑(i+1:Nat)=j+1+i by omega]
  have e := a.after (m:=1) 8 (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.trans ((attach.response x x j false 8).trans (Bool.false_xor _))

theorem inverse.correct {base target : Row} {j : Int} {n w z : Nat}
    (a : Has base j 16 w) (b : Has target (j-n) n z) :
    Has (aim base target j 8 n) (j-n) (n+16) (inverse w z n) := by
  induction n generalizing z with
  | zero => simpa [inverse,aim] using a
  | succ n ih =>
    let x := aim base target j 8 n
    let p := inverse w (z/2) n
    let c := j-1-n
    have t : Has target (j-n) n (z/2) := by
      intro i l
      rw [← Nat.testBit_succ,b (i+1) (by omega),show j-↑(n+1:Nat)+↑(i+1:Nat)=j-n+i by omega]
    have f : Has x (j-n) (n+16) p := ih t
    have u : Has x (c+1) 16 p := by
      rw [show c+1=j-n by unfold c;omega]
      exact fun i l => f i (by omega)
    have d : z.testBit 0=target c := by
      rw [b 0 (by omega),show j-↑(n+1:Nat)+↑(0:Nat)=c by unfold c;omega]
    rw [inverse,aim,show j-↑(n+1:Nat)=c by unfold c;omega]
    let q := target c ^^ (x c ^^ frame x 8 c)
    rw [d,corrected x c p u]
    intro i l
    change (2*p+q.toNat).testBit i=attach x x c q (c+i)
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero,attach,if_neg (by omega),if_pos rfl,Nat.testBit_zero]
      cases q <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ,show (2*p+q.toNat)/2=p by cases q <;> simp <;> omega,
        f _ (by omega),attach,if_pos (by omega),show c+↑(i+1:Nat)=j-n+i by unfold c;omega]

theorem packed.correct (j : Int) (ws : List Nat) :
    Has (load j ws) (j-16*ws.length) (16*ws.length) (packed ws) := by
  cases ws with
  | nil => exact fun i h => False.elim (Nat.not_lt_zero i h)
  | cons w ws =>
    rw [load,packed,List.length_cons,show j-16*↑(ws.length+1:Nat)=j-16-↑(16*ws.length:Nat) by omega,
      show 16*(ws.length+1)=16*ws.length+16 by omega]
    refine inverse.correct ?_ ?_
    · intro i l
      rw [place,if_pos (by omega),show (j-16+↑i-(j-16)).toNat=i by omega]
    have h := packed.correct (j-16) ws
    simpa using h

def bits (credit : Bool) (k l x y : Nat) :=
  let ws := program credit k l x y
  Plan.Packed.join 1 (16*ws.length) (packed ws) 3

theorem bits.correct (credit : Bool) (j : Int) (k l x y : Nat) :
    let n := 16*(k+1+l)
    Has (start credit j k l x y) (j-n) (n+2) (bits credit k l x y) := by
  let ws := program credit k l x y
  have e : ws.length=k+1+l := size _ _ _ _ _
  dsimp only
  rw [← e]
  apply Packet.Has.append
  · intro i hi
    change (packed ws).testBit i=seed j ws true (j-↑(16*ws.length:Nat)+i)
    rw [seed,if_neg (by omega),if_neg (by omega),packed.correct j ws _ hi,
      show j-↑(16*ws.length:Nat)=j-16*ws.length by omega]
  rw [Int.sub_add_cancel]
  intro i hi
  change Nat.testBit 3 i=seed j ws true (j+i)
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero,seed,if_pos rfl]
    rfl
  rw [seed,if_neg (by omega),if_pos (by omega)]
  rfl

end Rule30.Two.Duplex
