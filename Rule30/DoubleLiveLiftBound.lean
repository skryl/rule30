import Rule30.DoubleLiveLiftRegister

/-!
The rightmost change on level j lies at worst four dyadic
half-periods and six cells beyond the beginning of the tail.
One extra full direction period in a fresh gate therefore places
the working ray past any prescribed stationary site.
-/
namespace Rule30.Two.Lift
open Ladder (Field Tail P wall tile beat)
open Ruler (frame front add)
open Rotor.Front.Pair.Compass

variable {r : Nat → Int} {x : Row} {d : Int} {j t i n k : Nat}

private theorem separation (v : Fin 155) (h : ∀ k : Fin 7,
    tile.testBit ((4*v.val+k.val)%155)=tile.testBit ((33*v.val+k.val)%155)) :
    v.val%5=0 := by decide +revert +kernel

theorem lower (z : Tail x d) (h : Field r (frame x t)) (j : Nat) :
    d-4*↑(P j)-6≤r j := by
  obtain ⟨a,e⟩ := exists_rightmost (r:=0) (z.no_return j)
    (fun b l => ((Pulse.dark z.dark _).2 b l).trans (z.dark b l).symm)
  have u := front (Ladder.odd_repeat e 77) t
  rw [←add,Nat.add_comm,show 2*P j*(2*77+1)=310*2^j by unfold P;omega,add] at u
  rw [(h.rays j).unique u]
  by_cases q : d-4*↑(P j)-6≤a
  · exact q
  let v : Fin 155 := ⟨P j%155,by omega⟩
  have nz := Ladder.dyadic_nonzero j
  have p : v.val%5≠0 := by unfold v;dsimp;omega
  refine False.elim (p (separation v ?_))
  intro k
  let c := d-4*↑(P j)-↑k.val
  have w := z.west_at (2*P j) c (by unfold c;omega)
  have va : a<c := by unfold c;omega
  rw [e.2 _ va,z.west _ (by unfold c;omega),Ladder.wall_step,wall,wall,
    show ((d-c)%155).toNat=(4*v.val+k.val)%155 by unfold c v;dsimp;omega,
    show ((d+29*↑(P j)-c)%155).toNat=(33*v.val+k.val)%155 by unfold c v;dsimp;omega] at w
  exact w

theorem repeat_hold (f : Field r x) (h : Hold x n (r (level n i)) true k) :
    Hold (slow x n (2*P i)) n (r (level n i)) true k := by
  rw [Nat.two_mul,slow_add]
  exact complement (f.after _) (complement f h)

theorem far_gate (h : Field r x) (lo n m : Nat) :
    ∃ i t, Gate r x lo n i t ∧ m≤i ∧ 2*P i≤t := by
  obtain ⟨w,g⟩ := h.still (stride n*(2*n))
  let i := lo+1+w+m
  have e (t : Nat) (l : t≤2*n) : slow x n t (r (level n i))=x (r (level n i)) :=
    g _ (by unfold level i;omega) _ (Nat.mul_le_mul_left _ l)
  obtain ⟨k,l,b,a⟩ := acquire h e
  have c : lo<level n i := by unfold level i;omega
  exact ⟨i,k+2*P i,⟨c,by omega,b,by rw [slow_add];exact repeat_hold (h.after _) a⟩,
    by unfold i;omega,by omega⟩

theorem crosses (z : Tail x d) (h : Field r (frame x t)) {m : Nat}
    (a : m+(-d).toNat+200≤i) (l : 2*P i≤k) :
    m≤310*(stride n*k) ∧
      11<↑(310*(stride n*k):Nat)+r (level n i) := by
  have b := lower z h (level n i)
  have e : i<P (level n i) :=
    Nat.lt_of_le_of_lt (show i≤level n i by unfold level;omega) Nat.lt_two_pow_self
  have g := Nat.mul_le_mul_left (stride n) l
  rw [Nat.mul_left_comm,power_add] at g
  omega

end Rule30.Two.Lift
