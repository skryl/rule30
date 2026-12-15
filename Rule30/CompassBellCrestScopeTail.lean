import Rule30.Plan.Pass

/-!
Five consecutive alternating outputs force a predecessor pair, even
if the entire higher suffix of the predecessor is unknown. This lets
a finite observer recover earlier rows without a global inverse.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope

def Alt (x : Row) (B : Int) := ∀ j≥B, x (j+1)= !x j

def Match (x y : Row) (R : Int) := ∀ j, 0≤j → j≤R → x j=y j

variable {x y : Row} {B R : Int}

theorem Alt.next (h : Alt x B) : Alt (step x) (B+1) := by
  intro j l
  have z : x j= !x (j-1) := by simpa using h (j-1) (by omega)
  rw [step,step,Int.add_sub_cancel,h (j+1) (by omega),h j (by omega),z]
  cases x (j-1) <;> decide

theorem Alt.after (h : Alt x B) (t : Nat) : Alt (run x t) (B+↑t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [run,show B+↑(t+1:Nat)=B+↑t+1 by omega]
    exact ih.next

theorem Match.swap (m : Match x y R) : Match y x R :=
  fun j l u => (m j l u).symm

theorem Match.restrict (m : Match x y R) {Q : Int} (l : Q≤R) : Match x y Q :=
  fun j h g => m j h (Int.le_trans g l)

def pull (b : Bool) (u : Bool × Bool) : Bool × Bool := (localRule b u.1 u.2,u.1)

private theorem pulled (x : Row) (j : Int) :
    pull (step x j) (x j,x (j+1))=(x (j-1),x j) := by
  exact (show ∀ a b c, pull (localRule a b c) (b,c)=(a,b) by decide) (x (j-1)) (x j) (x (j+1))

private theorem synchronized : ∀ b : Bool, ∀ u : Bool × Bool,
    pull b (pull (!b) (pull b (pull (!b) (pull b u))))=(!b,b) := by
  rintro b ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> decide

private theorem forced (j : Int) (b : Bool)
    (a : step x (j+1)=b) (c : step x (j+2)= !b)
    (d : step x (j+3)=b) (e : step x (j+4)= !b) (f : step x (j+5)=b) :
    (x j,x (j+1))=(!b,b) := by
  have r (k : Int) (p : Bool) (h : step x (j+k)=p) :
      pull p (x (j+k),x (j+(k+1)))=(x (j+(k-1)),x (j+k)) := by
    rw [←h,←Int.add_assoc,pulled,show j+k-1=j+(k-1) by omega]
  have r1 := r 1 _ a
  have r2 := r 2 _ c
  have r3 := r 3 _ d
  have r4 := r 4 _ e
  have r5 := r 5 _ f
  simp only [Int.sub_self,Int.add_zero,
    show (5-1:Int)=4 by decide,show (4-1:Int)=3 by decide,show (3-1:Int)=2 by decide,
    show (2-1:Int)=1 by decide,show (4+1:Int)=5 by decide,show (3+1:Int)=4 by decide,
    show (2+1:Int)=3 by decide,show (1+1:Int)=2 by decide] at r1 r2 r3 r4 r5
  have g := synchronized b (x (j+5),x (j+(5+1)))
  rw [r5,r4,r3,r2,r1] at g
  exact g

theorem peel (m : Match (step x) (step y) (R+5)) (z : 0≤R)
    (a : step x (R+2)= !step x (R+1)) (b : step x (R+3)=step x (R+1))
    (c : step x (R+4)= !step x (R+1)) (d : step x (R+5)=step x (R+1)) :
    Match x y R := by
  have h : (x R,x (R+1))=(y R,y (R+1)) :=
    (forced R _ rfl a b c d).trans (forced R _ (m _ (by omega) (by omega)).symm
      ((m _ (by omega) (by omega)).symm.trans a)
      ((m _ (by omega) (by omega)).symm.trans b)
      ((m _ (by omega) (by omega)).symm.trans c)
      ((m _ (by omega) (by omega)).symm.trans d)).symm
  have g (k : Nat) (l : ↑k≤R) :
      (x (R-↑k),x (R-↑k+1))=(y (R-↑k),y (R-↑k+1)) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [show R-↑(k+1:Nat)=R-↑k-1 by omega, Int.sub_add_cancel,
        ←pulled,←pulled y,m _ (by omega) (by omega),ih (by omega)]
  intro j l u
  have q := g (R-j).toNat (by omega)
  rw [show R-↑(R-j).toNat=j by omega] at q
  exact (Prod.mk.inj q).1

theorem peelAlt (m : Match (step x) (step y) (R+5)) (z : 0≤R) (h : Alt (step x) (R+1)) :
    Match x y R := by
  have a : step x (R+2)= !step x (R+1) := by
    simpa only [show R+1+1=R+2 by omega] using h (R+1) (by omega)
  have b : step x (R+3)= !step x (R+2) := by
    simpa only [show R+2+1=R+3 by omega] using h (R+2) (by omega)
  have c : step x (R+4)= !step x (R+3) := by
    simpa only [show R+3+1=R+4 by omega] using h (R+3) (by omega)
  have d : step x (R+5)= !step x (R+4) := by
    simpa only [show R+4+1=R+5 by omega] using h (R+4) (by omega)
  rw [a,Bool.not_not] at b
  rw [b] at c
  rw [c,Bool.not_not] at d
  exact peel m z a b c d

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
