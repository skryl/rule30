import Rule30.CompassBorrowPages
import Rule30.DoubleGuardCore

/-!
A signed Rule 30 trajectory through an arbitrary finite word at the
Decade clock. Translate the rightmost bit to site 53 only while using
the existing inverse. In world coordinates, site zero stays fixed.
-/
namespace Rule30.Double
open Rotor Rotor.Front.Pair.Compass Ruler
open Four.Signed (West East earlier alarm)
open Switch (Strip)

def seed (w : Nat) : Row := fun j => Quick.Decade.row w (j+1)

theorem seed.low (w i : Nat) : seed w i = w.testBit i := by
  rw [seed,Quick.Decade.row,show (i:Int)+1=1+i by omega,Quick.Decade.east]

theorem seed.west (w : Nat) : West (seed w) (-1) := by
  intro i
  rw [seed,Quick.Decade.row,show (-1:Int)-i+1= -↑i by omega,Quick.Decade.west]

def offset (w : Nat) : Int := ↑w.log2-53
def centered (w : Nat) : Row := fun j => seed w (j+offset w)

theorem centered.east (w : Nat) : East (centered w) := by
  intro j hj
  obtain ⟨i,h⟩ : ∃ i : Nat, j+offset w=i := ⟨(j+offset w).toNat,by unfold offset;omega⟩
  rw [centered,h,seed.low]
  exact Watched.short _ _ (by unfold offset at h;omega)

theorem centered.west (w : Nat) : West (centered w) (-1-offset w) := by
  intro i
  rw [centered,show (-1:Int)-offset w-i+offset w= -1-i by omega,seed.west]

/-- Signed time in the right-moving frame, measured in single ticks. -/
def page (w : Nat) : Int → Row
  | .ofNat n => frame (seed w) n
  | .negSucc n => fun j => earlier (centered w) (n+1) (j-offset w)

theorem page.pos (w n : Nat) : page w n=frame (seed w) n := rfl
theorem page.zero (w : Nat) : page w 0=seed w := by
  rw [show (0:Int)=↑(0:Nat) by rfl,pos,origin]

theorem page.neg (w n : Nat) :
    page w (-↑n)=fun j => earlier (centered w) n (j-offset w) := by
  cases n with
  | zero =>
    funext j
    rw [Int.natCast_zero,Int.neg_zero,zero,earlier,centered,Int.sub_add_cancel]
  | succ n => rfl

theorem page.east (w : Nat) (z : Int) : ∀ j>↑w.log2, page w z j=false := by
  intro j hj
  cases z with
  | ofNat n =>
    have e := (centered.east w).after n (j-offset w) (by unfold offset;omega)
    unfold centered at e
    rw [frame,Switch.translate,show j-offset w+↑n+offset w=j+n by omega] at e
    exact e
  | negSucc n => exact earlier.east (centered.east w) _ _ (by unfold offset;omega)

private theorem shifted_frame (x : Row) (d : Int) (t : Nat) :
    frame (fun j => x (j-d)) t = fun j => frame x t (j-d) := by
  funext j
  simp only [frame,Int.sub_eq_add_neg,Switch.translate]
  rw [show j+↑t+ -d=j+ -d+↑t by omega]

theorem page.succ (w : Nat) (z : Int) : frame (page w z) 1=page w (z+1) := by
  by_cases p : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [show (n:Int)+1=↑(n+1:Nat) by omega,pos,pos,add]
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z= -↑(n+1:Nat) := ⟨(-z-1).toNat,by omega⟩
  rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega,neg,neg,shifted_frame,
    show n+1=1+n by omega,earlier.after (centered.east w)]

theorem page.after (w : Nat) (z : Int) (t : Nat) :
    frame (page w z) t=page w (z+t) := by
  induction t with
  | zero => rw [origin,Int.natCast_zero,Int.add_zero]
  | succ t ih => rw [add,ih,succ,show z+↑t+1=z+↑(t+1:Nat) by omega]

/-- At each command, the far left is a copy of one and the same period. -/
theorem page.west (w : Nat) (z : Int) : West (page w (64*z)) (Borrow.cut z) := by
  cases z with
  | ofNat n =>
    intro i
    have h := Borrow.page.west ↑n i
    rw [Borrow.page.pos,frame,show Borrow.cut ↑n= -1-157*(n:Int) from rfl] at h
    rw [show Int.ofNat n=(n:Int) from rfl,show (64:Int)*↑n=↑(64*n:Nat) by omega,pos,
      show Borrow.cut ↑n= -1-157*(n:Int) from rfl,frame,← h]
    apply light_cone
    intro j _ hj
    obtain ⟨k,rfl⟩ : ∃ k : Nat, j= -1-↑k := ⟨(-1-j).toNat,by omega⟩
    rw [seed.west,Borrow.seed.west]
  | negSucc n =>
    intro i
    rw [show (64:Int)*Int.negSucc n= -↑(2*(32*(n+1)):Nat) by omega,neg,Borrow.cut]
    dsimp only
    have h := (centered.west w).earlier (centered.east w) (32*(n+1)) i
    rw [show (-1:Int)-928*↑(n+1:Nat)-i-offset w=
      -1-offset w-29*↑(32*(n+1):Nat)-i by omega]
    exact h

def world (w : Nat) (z : Int) : Row := fun j => page w z (j-z)

theorem world.zero (w : Nat) : world w 0=seed w := by
  funext j
  rw [world,page.zero,Int.sub_zero]

theorem world.east (w : Nat) (z : Int) : ∀ j>↑w.log2+z, world w z j=false :=
  fun _ h => page.east _ _ _ (by omega)

theorem world.west (w : Nat) (z : Int) : West (world w (64*z)) (Borrow.cut z+64*z) := by
  intro i
  rw [world,show Borrow.cut z+64*z-i-64*z=Borrow.cut z-i by omega]
  exact page.west _ _ i

theorem world.after (w : Nat) (z : Int) (t : Nat) :
    run (world w z) t=world w (z+t) := by
  funext j
  have e := Switch.translate (page w z) (-z) t j
  simp only [← Int.sub_eq_add_neg] at e
  rw [show run (world w z) t j=run (page w z) t (j-z) from e,
    world,← page.after,frame,show j-(z+↑t)+↑t=j-z by omega]

theorem world.pos (w n : Nat) : world w n=run (seed w) n := by
  rw [← zero,after,Int.zero_add]

theorem world.strip (w : Nat) (z j : Int) : ∃ q, Strip (world w z) j q := by
  let n := (↑w.log2+z-j+1).toNat
  let b := List.ofFn fun i : Fin n => world w z (j+i.val)
  refine ⟨Watched.pack b,?_⟩
  intro i
  rw [Watched.pack_bit]
  by_cases h : i<n
  · rw [List.getElem?_eq_getElem (by simpa only [b,List.length_ofFn] using h)]
    simp only [Option.getD_some,b,List.getElem_ofFn]
  rw [List.getElem?_eq_none (by simp only [b,List.length_ofFn];omega),
    world.east w z _ (by unfold n at h;omega)]
  rfl

theorem strip_unique {x : Row} {j : Int} {v w : Nat} (h : Strip x j v) (k : Strip x j w) :
    v=w := Nat.eq_of_testBit_eq fun i => (h i).symm.trans (k i)

theorem strip_after {x : Row} {j : Int} {v : Nat} (h : Strip x j v) (t : Nat) :
    Strip (run x t) (j+t) (power t v) := by
  intro i
  rw [power_sweep,← h.after t,frame,show j+↑t+↑i=j+↑i+↑t by omega]

theorem seed.shift (w d : Nat) : Strip (seed w) d (w >>> d) := by
  intro i
  rw [show (d:Int)+↑i=↑(d+i:Nat) by omega,seed.low,Nat.testBit_shiftRight]

theorem world.back {w q d : Nat} (h : Strip (world w (-↑d)) 0 q) :
    power d q=w >>> d := by
  have e := strip_after h d
  rw [after,show -(d:Int)+↑d=0 by omega,zero,Int.zero_add] at e
  exact strip_unique e (seed.shift w d)

end Rule30.Double
