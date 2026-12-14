import Rule30.CompassBorrowTest

/-!
Place the returning zero test just to the right of a stationary
clock. A page uses moving coordinates. The corresponding world
row is the ordinary configuration at the given signed rank.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Four.Signed (East West earlier)

def literal := 0x258e30080000a7
def seed : Row := fun j => Quick.Decade.row literal (j+1)

theorem seed.low (i : Nat) : seed i=literal.testBit i := by
  rw [seed,Quick.Decade.row,show (i:Int)+1=1+i by omega,Quick.Decade.east]

theorem seed.east : East seed := by
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=i := ⟨j.toNat,by omega⟩
  rw [low]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show literal<2^54 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem seed.west : West seed (-1) := by
  intro i
  rw [seed,Quick.Decade.row,show (-1:Int)-i+1= -↑i by omega,Quick.Decade.west]

theorem seed.live : Live seed ⟨false,false,false⟩ := by
  intro i
  by_cases hi : i<32
  · rw [show (22:Int)+↑i=↑(22+i:Nat) by omega,low]
    exact (show ∀ k : Fin 32, literal.testBit (22+k.val)=
      (Port.mk false false false).code.testBit k.val by decide +kernel) ⟨i,hi⟩
  rw [east _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show (Port.mk false false false).code<2^32 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem seed.second : Borrow.second seed=false := by
  have a : seed 21=false := (low 21).trans (by decide)
  have b : frame seed 23 21=
      (Four.sweep 1 ((Port.mk false false false).ext (seed 21)) 23).testBit 0 :=
    live.extend.after 23 0
  rw [Borrow.second,b,a]
  decide +kernel

def page : Int → Row
  | .ofNat n => frame seed (64*n)
  | .negSucc n => earlier seed (64*(n+1))

def cut : Int → Int
  | .ofNat n => -1-157*(n:Int)
  | .negSucc n => -1-928*↑(n+1:Nat)

theorem page.pos (n : Nat) : page n=frame seed (64*n) := rfl

theorem page.zero : page 0=seed := by
  rw [show (0:Int)=↑(0:Nat) by rfl,pos,Nat.mul_zero,origin]

theorem page.neg (n : Nat) : page (-↑n)=earlier seed (64*n) := by
  cases n with
  | zero => rw [Int.natCast_zero,Int.neg_zero,zero,Nat.mul_zero,earlier]
  | succ n => rfl

theorem page.east (z : Int) : East (page z) := by
  cases z with
  | ofNat n => exact seed.east.after _
  | negSucc n => exact earlier.east seed.east _

/-- The far left aligns with the same 155-site clock as the switch.
The cone at the cut is wholly within their common periodic region. -/
theorem page.west (z : Int) : West (page z) (cut z) := by
  cases z with
  | ofNat n =>
    intro i
    have a := Switch.page.west false ↑n i
    rw [Switch.page.pos,frame,show Switch.cut ↑n= -2263-157*(n:Int) from rfl] at a
    rw [page,cut,frame,← a,
      show (-2263:Int)-157*↑n-↑i+↑(64*n:Nat)= -1-157*↑n-↑i+↑(64*n:Nat)+(-2262)
        by omega,← Switch.translate (Switch.seed false) (-2262)]
    apply light_cone
    intro j _ hi
    obtain ⟨k,rfl⟩ : ∃ k : Nat, j= -1-↑k := ⟨(-1-j).toNat,by omega⟩
    rw [seed.west,show (-1:Int)-k+(-2262)= -2263-k by omega,Switch.seed.west]
  | negSucc n =>
    rw [page,cut,show 64*(n+1)=2*(32*(n+1)) by omega,
      show (-1:Int)-928*↑(n+1:Nat)= -1-29*↑(32*(n+1):Nat) by omega]
    exact seed.west.earlier seed.east _

theorem page.next (z : Int) : frame (page z) 64=page (z+1) := by
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [show (n:Int)+1=↑(n+1:Nat) by omega,pos,pos,Nat.mul_succ,add]
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z= -↑(n+1:Nat) := ⟨(-z-1).toNat,by omega⟩
  rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega,neg,neg,
    show 64*(n+1)=64+64*n by omega,earlier.after seed.east]

theorem page.after (z : Int) (n : Nat) :
    frame (page z) (64*n)=page (z+n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,next,show z+↑n+1=z+↑(n+1:Nat) by omega]

def world (z : Int) : Row := fun j => page z (j-64*z)

theorem world.zero : world 0=seed := by
  funext j
  rw [world,page.zero,show j-64*0=j by omega]

theorem world.east (z : Int) : ∀ j≥54+64*z, world z j=false :=
  fun _ _ => page.east _ _ (by omega)

theorem world.west (z : Int) : West (world z) (cut z+64*z) := by
  intro i
  rw [world,show cut z+64*z-i-64*z=cut z-i by omega]
  exact page.west _ i

theorem world.at (z : Int) (t : Nat) (j : Int) :
    run (world z) t j=frame (page z) t (j-64*z-t) := by
  have e := Switch.translate (page z) (-(64*z)) t j
  simp only [← Int.sub_eq_add_neg] at e
  rw [show run (world z) t j=run (page z) t (j-64*z) from e,frame]
  congr 1
  omega

theorem world.after (z : Int) (n : Nat) :
    run (world z) (64*n)=world (z+n) := by
  funext j
  rw [world.at,page.after,world,show j-64*z-↑(64*n:Nat)=j-64*(z+n) by omega]

theorem world.natural (n : Nat) : world n=run seed (64*n) := by
  rw [← zero,after,Int.zero_add]

end Rule30.Rotor.Front.Pair.Compass.Borrow
