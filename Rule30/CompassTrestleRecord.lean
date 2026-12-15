import Rule30.CompassTrestleSeries

/-!
Each index of Run counts actual west or east moves in the proof.
Neither number occurs in a guard. The finite output is the new shade.
This module refines an arbitrary first strict search at a valid power.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open Ruler (frame)
open ForwardLocal (signal sample probe Pass)
open ForwardBounce (Desk)
open Queue (budget)

def Run (x : Row) (v : Bank) (m n : Nat) (y : Row) (w : Bank) : Prop :=
  ∃ z u l, Seek x v m z u l ∧ Series l false z u n y w

variable {x y y' : Row} {l : Bool} {z v v' : Bank} {m n m' n' i h d j k : Nat}
  {a b : Desk}

theorem Run.unique (p : Run x z m n y v) (q : Run x z m' n' y' v') :
    m=m' ∧ n=n' ∧ y=y' ∧ v=v' := by
  obtain ⟨_,_,_,r,s⟩ := p
  obtain ⟨_,_,_,t,u⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r.unique t
  obtain ⟨rfl,rfl,rfl⟩ := s.unique u
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem first {y : ForwardLocal.Meter}
    (p : Pass d h l (sample h l x (budget d i)) n y) :
    y=sample h l x (budget d (i+n)) ∧ signal h l y ∧
      ∀ k, i<k → k<i+n → ¬signal h l (sample h l x (budget d k)) := by
  induction n generalizing i with
  | zero => cases p
  | succ n ih =>
    cases p with
    | stop r => exact ⟨ForwardLocal.addBeat ..,r,by intro k;omega⟩
    | more r s =>
      rw [ForwardLocal.addBeat] at r s
      obtain ⟨a,b,c⟩ := ih s
      refine ⟨by rwa [show i+(n+1)=i+1+n by omega],b,?_⟩
      intro k g e
      by_cases q : k=i+1
      · rw [q];exact r
      exact c k (by omega) (by omega)

theorem record (p : probe d a b i) (t : b.time=a.time+2^k)
    (r : b.lag<period d k) (g : a.lag<period d j) (c : j≤k) :
    Run a.scene (home d j a.lag) (b.lag-a.lag) (period d k) b.scene (home d k b.lag) ∧
      (home d k b.lag).shade.val=i := by
  obtain ⟨h,x,l,n,y,u,q,rfl,rfl⟩ := p
  dsimp only at t r ⊢
  obtain rfl := Nat.add_left_cancel t
  obtain ⟨m,w,b,v⟩ := seek u g c r
  have o : sample h l x (budget d 0)=⟨x,0⟩ := by simp [budget,sample]
  rw [←o] at q
  obtain ⟨f,k',A⟩ := first q
  rw [Nat.zero_add] at f A
  subst y
  rw [ForwardLocal.scene]
  refine ⟨⟨_,_,_,v,series (Nat.le_of_lt b) w ?_ k'⟩,rfl⟩
  intro j p
  have B := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤k from p)
  rw [Nat.pow_succ] at B
  have F := Nat.two_pow_pos j
  exact A _ F (by omega)

end Rule30.Rotor.Front.Pair.Compass.Trestle
