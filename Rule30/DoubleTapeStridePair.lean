import Rule30.DoubleTapeStrideLogic

/-!
Two *single-site* edits on the stock can meet after an arbitrary
number of 1010-tick periods. The first nonlinear interaction is
at T+4. At T+6 one cell computes NAND. For every fourth spacing
the computation also yields a guarded NAND at T+8.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

variable {x y z : Row} {n a : Nat}

private theorem edgeBits (u : Fin 3) (i : Fin 2) (q : Bool) :
    4+i.val<Quick.clear (bits false q 10) 10 u.val ∧
    (evolve (bits false q 10) u.val).testBit (4+i.val)=stock u.val (-6+i.val) := by
  decide +revert +kernel

theorem Flight.border (h : Flight x n) (u : Nat) (lt : u<time n+3)
    (j : Int) (lo : -6≤j) (hi : j< -4) : frame x u j=stock u j := by
  by_cases early : u<time n
  · simpa using h.arrive.2 u early j (by omega)
  let v := u-time n
  let i := (j+6).toNat
  have f : Fits (frame x (time n)) (-10) 10 (bits false true 10) :=
    h.word (a:=10) (pulse.short n) false true
  obtain ⟨pos,eq⟩ := edgeBits ⟨v,by unfold v;omega⟩ ⟨i,by unfold i;omega⟩ true
  have test := (Quick.reveal f v (4+i) pos).trans eq
  dsimp only at test
  rw [←add,show time n+v=u by unfold v;omega,
    show (-10:Int)+↑(4+i:Nat)=j by unfold i;omega,
    show (-6:Int)+↑i=j by unfold i;omega] at test
  rw [test,stock,stock]
  exact bit.same (by unfold v time;unfold time at early;omega)

theorem Flight.joinedLow (h : Flight x n)
    (low : ∀ i< -6, z i=y i) (high : ∀ i≥ -6, z i=x i)
    (stockY : ∀ i≥ -6, y i=stock 0 i) :
    ∀ u≤time n+3, ∀ i< -6, frame z u i=frame y u i := by
  apply Stride.clear low
  intro u lt i lo hi
  rw [same high _ i lo,same stockY _ i lo,phase,Nat.zero_add,h.border u lt i lo hi]

theorem Flight.before (h : Flight x n) (u : Nat) (lt : u<time n+4)
    (i : Int) (hi : i< -6) : frame x u i=stock u i := by
  have e := h.joinedLow (z:=x) (y:=stock 0)
    (fun j hj => Lane.early h j (by unfold point;omega)) (fun _ _ => rfl)
    (fun _ _ => rfl) u (by omega) i hi
  rwa [phase,Nat.zero_add] at e

def single (y : Row) (p : Bool) : Row := fun i => y i ^^ (p && decide (i= -7))
def pair (x : Row) (p q : Bool) := single (if q then x else stock 0) p

theorem single.high (y : Row) (p : Bool) (i : Int) (hi : -6≤i) :
    single y p i=y i := by simp [single,show i≠ -7 by omega]

theorem pair.edits (n : Nat) (p q : Bool) (i : Int) :
    pair (target n) p q i=
      ((stock 0 i ^^ (q && decide (i=point n))) ^^ (p && decide (i= -7))) := by
  cases q <;> simp [pair,single,target.toggle]

theorem Flight.separated (h : Flight x n) (p : Bool) (u : Nat) (lt : u<time n+4)
    (i : Int) (hi : i< -6) :
    frame (single x p) u i=frame (single (stock 0) p) u i := by
  refine h.joinedLow ?_ (single.high _ _) (single.high _ _) u (by omega) i hi
  intro j hj
  rw [single,single,Lane.early h _ (by unfold point;omega)]

theorem Flight.linear (h : Flight x n) (u : Nat) (lt : u<time n+4) (i : Int) :
    (frame (pair x true true) u i ^^ frame (pair x false true) u i)=
    (frame (pair x true false) u i ^^ frame (pair x false false) u i) := by
  by_cases low : i< -6
  · simp only [pair,if_true,if_false,Bool.false_eq_true,h.separated _ u lt i low]
  simp only [pair,if_true,if_false,same (single.high _ _) u _ (show -6≤i by omega)]
  simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem exactPeriod :
    reset (single (stock 0) true) 10 202 ∧ reset (single (stock 0) true) 14 808 := by
  decide +kernel

private theorem periodic {t : Nat}
    (e : reset (single (stock 0) true) a t) (s : t%101=0) (m : Nat) (p : Bool) :
    Returns (single (stock 0) p) (-↑a) (t*m) := by
  cases p
  · intro i _
    rw [show single (stock 0) false=stock 0 by funext j;simp [single],phase,stock,stock]
    exact bit.same (by rw [Nat.zero_add,Int.natCast_mul];simp [Int.add_emod,Int.mul_emod,
      show (↑t:Int)%101=0 by omega])
  have z := (back (single.high _ _) e s).repeatAt m 0
  rwa [Nat.add_zero,Ruler.origin] at z

def input (p q : Bool) (a : Nat) := pack (fun j =>
  let i := -↑a+(j:Int)
  single (stock 0) p i ^^ (q && decide (i= -2))) a

theorem Flight.input (h : Flight x n) (p q : Bool)
    (ret : Returns (single (stock 0) p) (-↑a) (time n)) :
    Fits (frame (pair x p q) (time n)) (-↑a) a (input p q a) := by
  intro j lt
  rw [Echo.input,pack_bit,decide_eq_true lt,Bool.true_and]
  let i : Int := -↑a+↑j
  have lo : -↑a≤i := by unfold i;omega
  have hi : i<0 := by unfold i;omega
  change frame (pair x p q) (time n) i=(single (stock 0) p i ^^ (q && decide (i= -2)))
  cases q
  · rw [pair,if_neg (by decide),ret _ lo,Bool.false_and,Bool.xor_false]
  rw [pair,if_pos rfl,Bool.true_and]
  by_cases small : i< -6
  · rw [h.separated _ _ (by omega) i small,ret _ lo,decide_eq_false (by omega),Bool.xor_false]
  rw [same (single.high x p) _ i (by omega),single.high _ _ _ (by omega)]
  have v := h.word (a:=10) (pulse.short n) false true (i+10).toNat (by omega)
  change frame x (time n) _=_ at v
  rw [bits,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show -↑(10:Nat)+↑(i+10).toNat=i by omega] at v
  simpa [code] using v

private theorem hits (p q : Bool) :
    (2<Quick.clear (input p q 10) 10 4 ∧
      (evolve (input p q 10) 4).testBit 2=(!p || q)) ∧
    (0<Quick.clear (input p q 10) 10 6 ∧
      (evolve (input p q 10) 6).testBit 0=(!(p && q))) ∧
    (1<Quick.clear (input p q 14) 14 8 ∧
      (evolve (input p q 14) 8).testBit 0=(!(p && q)) ∧
      (evolve (input p q 14) 8).testBit 1=true) := by decide +revert +kernel

theorem Flight.pairNand (h : Flight x n) (p q : Bool) :
    run (pair x p q) (time n+4) (time n-4)=(!p || q) ∧
    run (pair x p q) (time n+6) (time n-4)=(!(p && q)) := by
  have ret := periodic exactPeriod.1 (by decide) (5*n) p
  rw [show 202*(5*n)=time n by unfold time;omega] at ret
  have f := h.input (a:=10) p q ret
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_⟩ := hits p q
  have e := (Quick.reveal f 4 2 a).trans b
  have g := (Quick.reveal f 6 0 c).trans d
  rw [←add,frame,show -↑(10:Nat)+↑(2:Nat)+↑(time n+4:Nat)=↑(time n)-4 by omega] at e
  rw [←add,frame,show -↑(10:Nat)+↑(0:Nat)+↑(time n+6:Nat)=↑(time n)-4 by omega] at g
  exact ⟨e,g⟩

theorem Flight.guarded (h : Flight x (4*n)) (p q : Bool) :
    run (pair x p q) (time (4*n)+8) (time (4*n)-6)=(!(p && q)) ∧
    run (pair x p q) (time (4*n)+8) (time (4*n)-5)=true := by
  have ret := periodic exactPeriod.2 (by decide) (5*n) p
  rw [show 808*(5*n)=time (4*n) by unfold time;omega] at ret
  have f := h.input (a:=14) p q ret
  obtain ⟨a,b,c⟩ := (hits p q).2.2
  have e := (Quick.reveal f 8 0 (by omega)).trans b
  have g := (Quick.reveal f 8 1 a).trans c
  rw [←add,frame,show -↑(14:Nat)+↑(0:Nat)+↑(time (4*n)+8:Nat)=↑(time (4*n))-6 by omega] at e
  rw [←add,frame,show -↑(14:Nat)+↑(1:Nat)+↑(time (4*n)+8:Nat)=↑(time (4*n))-5 by omega] at g
  exact ⟨e,g⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
