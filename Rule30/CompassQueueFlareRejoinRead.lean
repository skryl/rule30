import Rule30.CompassQueueFlareRejoinCut

/-! Either history's original reader accepts both complete
generated words, using the same calibration for each comparison.
The rays are compared through the entire address-18 cutoff. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open Fast (Clock Top precision)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

theorem rewind {x : Row} {a d : Int} {u t : Nat} (b : ∀ i≥d,x i=false)
    (e : Top (frame x t) a (Ray.walk u t)) : Top x a u := by
  let y : Row := fun i => u.testBit (i-a).toNat
  have h : Top y a u := by
    intro i
    rw [show y _=u.testBit (a+↑i-a).toNat from rfl,
      show (a+↑i-a).toNat=i by omega]
  intro i
  by_cases g : x (a+↑i)=y (a+↑i)
  · exact g.trans (h i)
  have z : ∀ k>max d (a+↑u),x k=y k := by
    intro k l
    rw [b _ (by omega)]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt
      (by omega : u≤(k-a).toNat) Nat.lt_two_pow_self)).symm
  obtain ⟨j,r⟩ := exists_rightmost (fun eq => g (congrFun eq _)) z
  have l : a+↑i≤j := Int.le_of_not_gt (fun p => g (r.2 _ p))
  have f := Ruler.front r t
  apply False.elim
  apply f.1
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j=a+↑k := ⟨(j-a).toNat,by omega⟩
  exact (e k).trans ((h.run t) k).symm

variable (m : Nat) (a b : Bool)

def reader := clock (input a) m
def view : Row := fun i => contact m b (i+↑(ticks (input a)))
def ageAt (a b : Bool) := launch 9 (generated b)-launch 0 (input a)
def base (a : Bool) (m : Nat) := pos (input a) m-14

theorem ages : (reader m a).E+ageAt a b=launch 9 (generated b) := by
  change launch 0 (input a)+ageAt a b=_
  cases a <;> cases b <;> decide

theorem timing : ageAt a a=count (input a) := by cases a <;> decide

theorem separation : ageAt a true=ageAt a false+1024 := by cases a <;> decide

theorem original : view m a a=(reader m a).row (ageAt a a) := by
  rw [timing]
  rfl

theorem observed : Top (view m a b) (base a m) (body b) := by
  have h := (here m b).higher 3
  intro i
  rw [view,show base a m+↑i+↑(ticks (input a))=Key.address (26061+m)+↑(3:Nat)+↑i by
    unfold base pos pin Key.tap;rw [place];omega,h,body]

theorem later :
    (reader m a).row (ageAt a true)=frame ((reader m a).row (ageAt a false)) 2048 := by
  rw [separation,Clock.add,show (reader m a).P=2 from rfl]

theorem reference : Top ((reader m a).row (ageAt a b)) (base a m) (body b) := by
  have h := observed m a a
  rw [original] at h
  cases a <;> cases b
  · exact h
  · rw [later,←cross]
    exact h.run 2048
  · rw [later,←cross] at h
    apply rewind (d:=pos (input true) m+25) _ h
    intro i l
    rw [Clock.fixed _ _ _ (by change pos (input true) m+23≤i;omega)]
    dsimp only [reader,clock]
    exact blank (input true) m i l
  exact h

theorem equivalent :
    ∀ i>(reader m a).tap 18,view m a b i=(reader m a).row (ageAt a b) i := by
  intro i l
  have d : (reader m a).tap 18=pos (input a) m-15 := cut (input a) m
  let k := (i-base a m).toNat
  have e : base a m+↑k=i := by unfold k base;omega
  have h := (observed m a b k).trans (reference m a b k).symm
  rw [e] at h
  exact h

theorem complete :
    (reader m a).parse (view m a b) 9 (generated b)=true :=
  Late.transfer (show precision 9 (generated b)≤18 by cases b <;> decide) (equivalent m a b)
    (((reader m a).parsed (ages m a b) ..).mpr ⟨rfl,rfl⟩)

theorem only (j : Nat) (u : Word) :
    (reader m a).parse (view m a b) j u=true ↔ j=9 ∧ u=generated b := by
  refine ⟨fun h => Late.unique h (complete m a b),?_⟩
  rintro ⟨rfl,rfl⟩
  exact complete m a b

theorem sees :
    (reader m a).Mark 4 3 (view m a b) ↔ b=true := by
  constructor
  · rintro ⟨j,u,_,h⟩
    exact (List.cons.inj ((only m a b j _).mp h).2).1.symm
  rintro rfl
  exact ⟨9,[false],rfl,complete m a true⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
