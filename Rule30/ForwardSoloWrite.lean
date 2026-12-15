import Rule30.ForwardSoloScan

/-!
A write is an internal scan, one strict probe, and a first
return. During the scan the walker moves at +8. During the
probe it moves at +8 on each west tick and at +8 minus the
discount on each east tick. It then returns at +8.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Queue (budget)
open Pulse (Word)
open ForwardTandem (Film)
open ForwardBounce (Desk Survey Search Follows point scale)
open ForwardLocal (Steps steps Home ride now charge fare rate inject)

def Write (d : Nat) (H : Search) (late bit : Bool) (a : Desk) (x : Int) (t : Nat) :=
  ∃ b c k y z, Survey H a b ∧ Steps 8 x (now d b-now d a) y ∧
    H b c k ∧ ride d 8 (discount late bit) b c y z ∧
    Home 8 (now d c) z (budget d t)

variable {L : Film} {O d n t u : Nat} {H : Search} {R : Desk → Prop} {a : Desk}
  {w : Word} {late bit : Bool} {x : Int}

theorem home (r : t≤u) (f : x+8*((u:Int)-t)=0) : Home 8 t x u := by
  induction m : u-t generalizing t x with
  | zero =>
    have k : u=t := by omega
    subst u
    simp at f
    subst x
    exact .stop
  | succ m ih =>
    exact .tick (by omega) (ih (by omega) (by omega) (by omega))

theorem Write.unique (f : Follows O d H R)
    (h : Write d H late bit a x t) (g : Write d H late bit a x u) : t=u := by
  obtain ⟨_,_,_,_,_,s,i,j,⟨_,k,m⟩,l⟩ := h
  obtain ⟨_,_,_,_,_,s',i',j',⟨_,k',m'⟩,l'⟩ := g
  obtain rfl := s.unique f s'
  obtain ⟨rfl,rfl⟩ := f.unique j j'
  obtain rfl := i.exact.trans i'.exact.symm
  obtain rfl := k.exact.trans k'.exact.symm
  obtain rfl := m.exact.trans m'.exact.symm
  exact inject d (l.unique l')

theorem System.write (s : System L O d H R) (g : R a)
    (h : O+a.time=point late n w) (bit : Bool) :
    ∃ t, Write d H late bit a (8*a.lag) t ∧ O+t=point true n (w++[bit]) ∧
      R (reset L t) := by
  obtain ⟨b,c,j,v,l,i,r,q,u⟩ := s.approach g h bit
  let t := a.time+discount late bit*scale n w
  have e : O+t=point true n (w++[bit]) := by
    unfold t
    rw [←Nat.add_assoc,h,shift]
  have z : 0<O+t := by
    rw [e]
    have y := (ForwardBounce.stage_range n (w++[bit])).1
    change 0<ForwardBounce.date n (w++[bit])
    rw [ForwardBounce.date_stage];omega
  refine ⟨t,⟨b,c,j,_,_,v,steps _ _ _,i,(fare r 8 _ _ (discount late bit)).mpr rfl,
    home (Nat.le_of_lt u) ?_⟩,e,s.restart t z⟩
  have m := show now d a=budget d a.time+a.lag from rfl
  rw [charge,q,rate d 8,ForwardDuet.times,rate d (discount late bit)]
  cases late <;> cases bit <;> simp [discount] <;> omega

end Rule30.ForwardSolo
