import Rule30.TrackFrontTowerDivide

namespace Rule30.TrackFront.Tower
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low)
open TrackHeartbeat (Beat Settles)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 420000

/-! A finite end to the settling columns, or a sequence of
proper period increases. In the second case one orbit realizes
all the periods with no transient. -/

variable {x : Row} {i j a : Int} {p q : Nat}

def Boundary (x : Row) (i : Int) := ∀j,Settles x j ↔ j<i

theorem frontier (h : Quiet x a) (u : ¬Complete x) :
    ∃b,a≤b ∧ Boundary x b := by
  have g : ∃n : Nat,¬Settles x (a+↑n) := by
    apply Classical.byContradiction
    intro f
    apply u
    intro i
    have z : Settles x (a+↑(i-a).toNat) := Classical.byContradiction
      (fun e => f ⟨(i-a).toNat,e⟩)
    exact settled h (past h z (by omega))
  obtain ⟨k,v,l⟩ := first g
  refine ⟨a+↑k,by omega,?_⟩
  intro j
  constructor
  · intro f
    apply Int.lt_of_not_ge
    intro e
    exact v (past h f e)
  intro e
  by_cases d : j<a
  · exact ⟨11,0,by decide,western h d⟩
  have z := Classical.not_not.mp (l (j-a).toNat (by omega))
  rwa [show a+↑(j-a).toNat=j by omega] at z

theorem failure (u : Least x i p) (g : Least x (i+1) q) (d : p<q) (T : Nat) :
    ∃t,T≤t ∧ run x (t+p) (i+1)≠run x t (i+1) := by
  apply Classical.byContradiction
  intro b
  obtain ⟨⟨v,s,y⟩,_⟩ := u
  apply g.2 p d
  refine ⟨v,max s T,?_⟩
  intro j l t w
  by_cases e : j=i+1
  · rw [e]
    exact Classical.byContradiction (fun r => b ⟨t,by omega,r⟩)
  exact y j (by omega) t (by omega)

structure Profile (x : Row) (a : Int) (f : Int → Nat) : Prop where
  minimal : ∀i,Least x i (f i)
  pure : ∀i,∀j,j≤i → Beat (origin x) j (f i) 0
  chain : ∀i j,i≤j → f i ∣ f j
  growth : ∀i,∃j,i<j ∧ 2*f i≤f j
  width : ∀i,i-a+143≤↑(Period.room (f i)).1

theorem alternatives (h : Quiet x a) :
    (∃b,a≤b ∧ Boundary x b) ∨ (Quiet (origin x) a ∧ ∃f,Profile x a f) := by
  by_cases v : Complete x
  · have m (i : Int) : ∃p,Least x i p := first (v i)
    let f := fun i => Classical.choose (m i)
    have r (i : Int) : Least x i (f i) := Classical.choose_spec (m i)
    refine .inr ⟨keeps v h,f,r,?_,fun i j e => divides (r i) (r j).1 e,?_,
      fun i => size h (r i).1⟩
    · intro i j d
      obtain ⟨l,t,b⟩ := (r i).1
      exact locked v (b j d) l
    intro i
    obtain ⟨j,q,y,g,_,c⟩ := jump h v (r i)
    have b := Nat.le_of_dvd (r j).1.1 (divides g (r j).1 (Int.le_refl _))
    exact ⟨j,y,by omega⟩
  exact .inl (frontier h v)

end Rule30.TrackFront.Tower
