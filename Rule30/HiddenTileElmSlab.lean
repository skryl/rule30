import Rule30.HiddenTileElmParity

/-! Read a complete westward step, including the first two
samples of the next station and the first lost clock bit. -/
namespace Rule30.HiddenTile.Elm.Slab
open Rotor.Front.Pair
open Rotor.Front
open Rotor.Front.Pair.Compass (Lane Leg bit stock)
open Fir (view)
open Ruler (frame)

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

dispatchCutCertificate middle 12276929368457721174388 769717933772
  6 11 67874500368965083586 72 20 80 21 0 1 0 60 16

variable {x : Row} {a i : Int} {t u w n k : Nat}

private theorem inside (h : Fits x a n w) (u : Nat) :
    Fits (frame x u) a (n-2*u) (evolve w u) := by
  induction u generalizing x n w with
  | zero => simpa only [Ruler.origin,evolve,Nat.mul_zero,Nat.sub_zero] using h
  | succ u ih =>
    by_cases l : n<2
    · intro i hi;omega
    have b : Fits x a (2+(n-2)) w := by rwa [Nat.add_sub_of_le (by omega)]
    rw [evolve,Nat.add_comm u,Ruler.add,show n-2*(1+u)=n-2-2*u by omega]
    apply ih
    intro i hi
    have z := b.next i hi
    rw [Nat.testBit_and,show mask (n-2)=Rule30.Plan.Packed.ones (n-2) by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true] at z
    exact z

private theorem join (w n k : Nat) : evolve w (n+k)=evolve (evolve w n) k := by
  induction n generalizing w with
  | zero => rw [Nat.zero_add,evolve]
  | succ n ih => rw [Nat.succ_add,evolve,ih,evolve]

theorem exposed (g : Lane .left x t a) (u i : Nat) (l : i+2*u<72 ∨ 20≤u ∧ i+2*u<87) :
    frame x u (a-47+↑i)=(evolve middle_word u).testBit i := by
  have a := Leg.entry (l:=.stayLeft) g
  have v : Mark middle_q0 72 middle_word x (_-47) := a
  rcases l with h|⟨h,f⟩
  · exact inside v.1 u i (by omega)
  have b := (middle _ _ v).1
  rw [show u=20+(u-20) by omega,Ruler.add,join]
  exact inside b.1 (u-20) i (by omega)

private theorem early : ∀ u : Fin 41,∀i : Fin 46,
    (i.val+u.val≤44 ∨ i.val+u.val=45 ∧ u.val<40) →
    (evolve middle_word u.val).testBit i.val=bit (48+11*↑u.val+↑i.val) := by decide +kernel

theorem quiet (g : Lane .left x t a) (l : u<41)
    (h : i≤a-3 ∨ i=a-2 ∧ u<40) :
    run x u i=bit (95+(i-a)+10*↑u) := by
  have p : run x u i=stock (t+u) (i-↑u) := by
    rw [←show frame x u (i-↑u)=run x u i by rw [frame,Int.sub_add_cancel]]
    by_cases e : i-↑u<a-47
    · exact (g.left 1).2 _ (by omega) _ (by omega)
    let j := (i-↑u-(a-47)).toNat
    have f : a-47+↑j=i-↑u := by unfold j;omega
    have z := exposed g u j (by omega)
    rw [f,early ⟨u,l⟩ ⟨j,by omega⟩ (by dsimp;omega)] at z
    rw [z,Compass.stock]
    have y := g.1
    change (95+a+11*↑t)%101=95 at y
    exact bit.same (by dsimp;omega)
  rw [p,Compass.stock]
  have y := g.1
  change (95+a+11*↑t)%101=95 at y
  exact bit.same (by omega)

end Rule30.HiddenTile.Elm.Slab
