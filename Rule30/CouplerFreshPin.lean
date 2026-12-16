import Rule30.CouplerFreshCut

/-! Choose the easternmost essential input of a finite collection
of raw readings. At its first effect the addressed site supplies
a literal XOR a constant, independently of the entire later suffix. -/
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

def Before (x y : Row) (w : Nat) := ∀i : Int,i<↑w → x i=y i

def sense (x : Row) (k t : Nat) := run (atAge x k) t (-1)

def Open (x : Row) (w k t j : Nat) :=
  ∃y z u, Before y x w ∧ Before y z j ∧ u≤t ∧ sense y k u≠sense z k u

theorem sensed (x : Row) (k t : Nat) :
    sense x k t=run x (52*k+t) (-26*(k:Int)-1) := by
  rw [sense,hold,aim,view_run,view,←run_add]
  congr 1

theorem far (a : Before x y w) (g : 26*k+t≤w) :
    sense x k t=sense y k t := by
  rw [sensed,sensed]
  exact light_cone (fun _ _ l=>a _ (by omega))

theorem Before.west (a : Before x y w) (g : 26*k≤w) :
    ∀i<0,atAge x k i=atAge y k i := by
  intro i l
  rw [hold,hold,aim,aim,view,view]
  exact light_cone (fun _ _ h=>a _ (by omega))

theorem Before.active (a : Before x y w) (g : 50≤w) (h : Active y D) : Active x D := by
  constructor
  · exact fun i l=>(a _ (by omega)).trans (h.1 i l)
  have e := h.2
  change word x 0 50=_
  rw [Center.words_equal (y:=y) (b:=0) (fun _ l=>a _ (by omega))]
  exact e

private theorem last (P : Nat → Prop) (w d : Nat) (a : P w) (b : ¬P (w+d)) :
    ∃j,w≤j ∧ P j ∧ ¬P (j+1) := by
  induction d generalizing w with
  | zero => exact (b a).elim
  | succ d ih =>
    by_cases e : P (w+1)
    · obtain ⟨j,g,f,u⟩ := ih (w+1) e (by rwa [show w+1+d=w+(d+1) by omega])
      exact ⟨j,by omega,f,u⟩
    exact ⟨w,by omega,a,e⟩

private theorem initialDiff (f g : Nat → Bool) (l : f t≠g t) :
    ∃u≤t,(∀s<u,f s=g s) ∧ f u≠g u := by
  have h (n : Nat) (q : ∃i≤n,f i≠g i) : ∃u≤n,(∀s<u,f s=g s) ∧ f u≠g u := by
    induction n with
    | zero =>
      obtain ⟨i,e,v⟩ := q
      exact ⟨i,e,fun _ j=>by omega,v⟩
    | succ n ih =>
      by_cases z : ∃i≤n,f i≠g i
      · obtain ⟨i,e,v⟩ := ih z
        exact ⟨i,by omega,v⟩
      obtain ⟨i,e,v⟩ := q
      exact ⟨i,e,fun _ j=>Classical.byContradiction fun d=>z ⟨_,by omega,d⟩,v⟩
  exact h t ⟨t,by omega,l⟩

theorem Open.last (h : Open x w k t w) :
    ∃j,w≤j ∧ Open x w k t j ∧ ¬Open x w k t (j+1) := by
  apply Fresh.last _ w (26*k+t) h
  rintro ⟨_,_,u,_,e,f,g⟩
  exact g (far e (by omega))

def Pin (y : Row) (w k t : Nat) (v : Bool) :=
  ∀z, Before z y w →
    Shared (atAge y k) (atAge z k) t ∧ sense z k t=(z w ^^ v)

private theorem unseen {J : Nat} (l : ¬Open x w k t (J+1))
    (a : Before y x w) (b : Before y z J) (e : y J=z J) (g : u≤t) :
    sense y k u=sense z k u := by
  apply Classical.byContradiction
  intro f
  refine l ⟨y,z,u,a,?_,g,f⟩
  intro i m
  by_cases q : i=↑J
  · rw [q];exact e
  exact b i (by omega)

theorem essential {J : Nat} (l : Open x w k t J) (s : ¬Open x w k t (J+1))
    (g : w≤J) (a : 26*k≤w) :
    ∃y u v, Before y x w ∧ J<26*k+u ∧ u≤t ∧ Pin y J k u v := by
  obtain ⟨y,z,i,p,r,o,d⟩ := l
  obtain ⟨u,q,c,f⟩ := initialDiff (sense y k) (sense z k) d
  have gap : J<26*k+u := by
    by_cases m : J<26*k+u
    · exact m
    exact (f (far r (by omega))).elim
  have m : y J≠z J := fun e=>f (unseen s p r e (by omega))
  have zx : Before z x w := fun j l=>(r j (by omega)).symm.trans (p j l)
  refine ⟨y,u,y J ^^ sense y k u,p,gap,by omega,?_⟩
  intro v n
  have yv : Before y v J := fun j l=>(n j l).symm
  have zv : Before z v J := fun j l=>(r j l).symm.trans (yv j l)
  have west := yv.west (k:=k) (by omega)
  by_cases b : y J=v J
  · refine ⟨⟨west,fun e h=>unseen s p yv b (by omega)⟩,?_⟩
    rw [←unseen s p yv b (show u≤t by omega),←b]
    exact (show ∀a b : Bool,b=(a ^^ (a ^^ b)) by decide) _ _
  have e : z J=v J := (show ∀a b c : Bool,a≠b → a≠c → b=c by decide) _ _ _ m b
  refine ⟨⟨west,fun i h=>(c i h).trans (unseen s zx zv e (by omega))⟩,?_⟩
  rw [←unseen s zx zv e (show u≤t by omega)]
  exact (show ∀a b c d : Bool,a≠b → c≠d → d=(b ^^ (a ^^ c)) by decide) _ _ _ _ b f

end Rule30.Coupler.Fresh
