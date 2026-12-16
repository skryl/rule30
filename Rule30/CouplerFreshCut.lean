import Rule30.CouplerFreshRead

/-! Both histories use one reader. The chosen age determines which
actual raw bit reaches it. The other branch keeps exactly the same
western half at the cut. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

variable {α β γ δ : Bool} {o l : Nat}

variable {op : Op} {D : Data}

theorem turned (h : Shared x y t) : Shared y x t :=
  ⟨fun j l=>(h.1 j l).symm,fun u l=>(h.2 u l).symm⟩

theorem select (h : Active x D) (op : Op) :
    ∃n m t,n≠m ∧ op.minimum≤n ∧ n≤op.minimum+2^op.width ∧
      op.minimum≤m ∧ m≤op.minimum+2^op.width ∧ op.width<t ∧ t≤horizon (-1) (2^op.width) ∧
      (∀j<↑op.width,atAge x n j=atAge x m j) ∧ Shared (atAge x n) (atAge x m) t ∧
      run (atAge x n) t (-1)=op.value ∧ run (atAge x m) t (-1)=(!op.value) := by
  obtain ⟨r,s,t,l,g,j,e,d,o,z,f⟩ := choice h op.minimum op.width
  have upper : t≤horizon (-1) (2^op.width) := by
    have k := Archive.capped (show 2*(s-r)≤2*2^op.width by omega)
    unfold horizon advanceBy at *
    omega
  by_cases v : run (atAge x r) t (-1)=op.value
  · rw [v] at f
    exact ⟨r,s,t,by omega,l,by omega,by omega,j,d,upper,e,z,v,
      (show ∀a b : Bool,a≠b → b=(!a) by decide) _ _ f⟩
  exact ⟨s,r,t,by omega,by omega,j,l,by omega,d,upper,fun i a=>(e i a).symm,turned z,
    (show ∀a b c : Bool,a≠b → a≠c → b=c by decide) _ _ _ f v,
    (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ v⟩

def Range (op : Op) (n t : Nat) :=
  op.minimum≤n ∧ n≤op.minimum+2^op.width ∧ op.width<t ∧ t≤horizon (-1) (2^op.width)

theorem paired (h : Active x D) (op : Op) :
    ∃n t y,Range op n t ∧ Against y op D n t ∧ Near y (atAge x n) 0 ∧
      Active (mark y t) (op.out op.value) := by
  obtain ⟨n,m,t,l,a,b,c,d,e,f,g,r,u,v⟩ := select h op
  let z := atAge x n
  let p := op.loader z t
  let y := mount p z
  have j : mount y (atAge x m)=mount p (atAge x m) := by
    funext i
    unfold y mount
    split <;> rfl
  have first := fire op (Archive.Socket.self z t)
  have second := fire op r
  change run z t (-1)=op.value at u
  rw [u] at first
  rw [v] at second
  have near : Near y (atAge x n) 0 := fun i i0=>if_neg (by omega)
  refine ⟨n,t,y,⟨a,b,e,f⟩,⟨x,m,h,l,c,d,fun i i0=>near i (by omega),?_⟩,near,first.2⟩
  rw [j]
  refine ⟨?_,?_,first.1,second.1⟩
  · intro i w
    rw [show y=mount p (atAge x n) from rfl,mount,mount,g i w]
  intro k w
  change run (mount (cable _ _ _) _) k (-1)=run (mount (cable _ _ _) _) k (-1)
  rw [openEast (Archive.Socket.self z t) (by omega) (by omega),
    openEast r (by omega) (by omega)]
  exact r.2 k w

def aim (x : Row) (T S : Nat) := view (run x T) (-(S:Int))

def fit (x y : Row) (T S : Nat) :=
  repair x T (-(S:Int)-1) (view y S)

theorem aimed (h : Near y (aim x t n) 0) :
    aim (fit x y t n) t n=y ∧ Near (fit x y t n) x (n+t) := by
  have e : ∀i : Int,-(n:Int)-1<i → view y n i=run x t i := by
    intro i l
    rw [view,h _ (by omega),aim,view,show -(n:Int)+(n+i)=i by omega]
  have f := Quick.Seven.Library.Steer.Back.restore e
  constructor
  · funext i
    rw [aim,fit,f.1,view,view,show (n:Int)+(-↑n+i)=i by omega]
  exact fun j l=>f.2 0 (by omega) j (by omega)

theorem Near.atCut (l : Near x y n) (u : o+t+k≤n) :
    Near (aim x t o) (aim y t o) k := by
  intro j f
  rw [aim,aim,view,view]
  exact light_cone (fun _ a _=>l _ (by omega))

theorem hold (x : Row) (n : Nat) : atAge x n=aim x (52*n) (26*n) := by
  rw [atAge,station,aim,show 26*(2*n)=52*n by omega,
    show position (2*n)= -((26*n:Nat):Int) by unfold position;omega]

theorem Near.kept (l : Near x y n) (u : 78*k+o≤n) :
    Near (atAge x k) (atAge y k) o := by
  rw [hold,hold]
  exact l.atCut (by omega)

theorem Near.record (l : Near x y 0) (a : Is y D) : Is x D := by
  unfold Is Has at *
  rw [Center.words_equal (y:=y) (b:=0) (fun _ _=>l _ (by omega)),a]

theorem generated (h : Active x D) (f : Near y (atAge x n) 0) :
    ∃z,Near z x 0 ∧ atAge z n=y ∧ ∀k≤n,Is (atAge z k) D := by
  rw [hold] at f
  have a := aimed f
  refine ⟨_,fun i l=>a.2 i (by omega),?_,fun k l=>(a.2.kept (by omega)).record (kept h k).2⟩
  rw [hold]
  exact a.1

end Rule30.Coupler.Fresh
