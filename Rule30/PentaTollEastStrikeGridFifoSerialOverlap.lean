import Rule30.PentaTollEastStrikeGridFifoSerialRing

/-! A finite literal obstruction. If the same repeated 16-bit code
occurs twice in a Rule 30 orbit, its second occurrence cannot cover
16 consecutive cells in the first occurrence's protected interior.
The claim allows every displacement and every exterior. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Ring
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 700

def move (a : Int) (x : Row) : Row := fun j => x (j-a)
def Strip (x : Row) (a : Int) (n : Nat) := ∀j,a≤j → j<a+n → x j=initial (j-a)

theorem moved (a : Int) (x : Row) (t : Nat) : run (move a x) t=move a (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    rw [Rule30.step,move,move,move,move,Rule30.step,show i-1-a=i-a-1 by omega,
      show i+1-a=i-a+1 by omega]

theorem noPhase (a : Int) {t : Nat} (l : 0<t) : run initial t≠move a initial := by
  intro e
  have c (k : Nat) : run initial (t*k)=move (a*k) initial := by
    induction k with
    | zero =>
      rw [Nat.mul_zero,Int.natCast_zero,Int.mul_zero]
      funext j
      rw [move,Int.sub_zero]
      rfl
    | succ k ih =>
      rw [Nat.mul_succ,run_add,ih,moved,e]
      funext j
      rw [move,move,move,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.sub_sub]
  apply never (t:=t*16) (by omega)
  rw [c]
  funext i
  rw [move,initial,plane,plane,show (i-a*↑(16:Nat))%16=i%16 by omega]

theorem overlap {x : Row} {t n m : Nat} {a b : Int} (h : Strip x a n)
    (g : Strip (run x t) b m) (l : 0<t) (z : Int)
    (u : a+t≤z) (v : z+16+t≤a+n) (r : b≤z) (s : z+16≤b+m) : False := by
  apply noPhase (b-a) l
  funext i
  let j := z+(i+a-z)%16
  have j1 : z≤j := by unfold j;omega
  have j2 : j<z+16 := by unfold j;omega
  have first : (j-a)%16=i%16 := by unfold j;omega
  have last : (j-b)%16=(i-(b-a))%16 := by unfold j;omega
  have e : run x t j=run (move a initial) t j := by
    apply light_cone
    intro k f d
    exact h k (by omega) (by omega)
  rw [g j (by omega) (by omega),moved,move,all] at e
  rw [all,move]
  rw [initial,plane,plane,first,last] at e
  exact e.symm

theorem blocked {x : Row} {t n : Nat} {a : Int} (h : Strip x a n) (l : 0<t)
    (v : 2*t+16≤n) : ¬Strip (run x t) a n := by
  intro g
  exact overlap h g l (a+t) (by omega) (by omega) (by omega) (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Ring
