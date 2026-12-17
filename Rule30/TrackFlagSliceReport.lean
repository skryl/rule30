import Rule30.TrackFlagSliceMark

/-! A closing marker cannot pair with an opening from a
different group or slot. The quiet interval would then contradict
the fixed high cell in the intervening Solo coast. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass.Pulse (Word)
open TrackFlag.Glide (P)
open TrackFlag.Walk (edge epoch within)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Slate (matchAt)
open Solo (Stamp finish)
open Single (mark report)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 2100000

def first (p : CTS.Program) (m e : Nat) := shift p m e+date p e
def last (p : CTS.Program) (m e : Nat) := shift p m e+finish p e+6

variable {p : CTS.Program} {r m u v e : Nat} {w : Word}

theorem expires (m : Nat) (w : Word) (g : 0<e) (l : edge p e+2≤u)
    (h : u≤finish p e+22) (f : ∀t,u<t → t<v → trace p w m (shift p m e+t)=false) :
    v+2<edge p (e+1) := by
  have y := Solo.expires (w:=w) (v:=min v (edge p (e+1))) h (by
    intro t a b
    have d := f t a (by omega)
    rw [sample w m g (by omega) (by omega)] at d
    exact d)
  omega

theorem needed (a : Stamp p) (h : report (fromTick (trace p w m) r) v) :
    ∃e,0<e ∧ matchAt (P p) w e ∧ r+4≤first p m e ∧ r+v+5=last p m e := by
  obtain ⟨b,u,s,k,h,q⟩ := h
  obtain ⟨e,j,g,y,l,f⟩ := opening (Fresh.shifted.mp s).2
  let i := r+v-shift p m e
  have d : r+v=shift p m e+i := by unfold i;omega
  have z (t : Nat) (o : j<t) (x : t<i) : trace p w m (shift p m e+t)=false := by
    have n := q (shift p m e+t-r) (by omega) (by omega)
    rwa [fromTick,Nat.add_sub_of_le (by omega : r≤shift p m e+t)] at n
  have n := expires m w g l f z
  have u₁ : mark (old p w) j :=
    (matching w m g l (by omega)).mp (by rw [←y];exact (Fresh.shifted.mp s).2)
  have v₁ : mark (old p w) i :=
    (matching w m g (by omega) n).mp (by rw [←d];exact (Fresh.shifted.mp b).2)
  have pp : report (old p w) i := by
    refine ⟨v₁,j,u₁,by omega,by omega,?_⟩
    intro t o x
    rw [←sample w m g (by omega) (by omega)]
    exact z t o x
  obtain ⟨e',c,t,y',v'⟩ := Solo.exact a.1 pp
  have ie : epoch p i=e := (within ..).mpr ⟨.inr (by omega),by omega⟩
  have ie' : epoch p i=e' :=
    Solo.during (by rw [v'];unfold finish;omega) (by omega)
  have key := ie'.symm.trans ie
  clear ie'
  subst e'
  have j' : j≤date p e-2 := by
    have t' := u₁.2.2.2.1
    by_cases b : date p e≤j
    · have c' : old p w j=false := Solo.quiet c t j b (by omega)
      exact False.elim (Bool.false_ne_true (c'.symm.trans t'))
    by_cases z' : j=date p e-2+1
    · have x : old p w (date p e-2+1)=false := y'.2.2.2.2.1
      rw [z'] at t'
      exact False.elim (Bool.false_ne_true (x.symm.trans t'))
    omega
  have l' := s.1
  exact ⟨e,g,⟨c,t⟩,by unfold first;omega,by unfold last;omega⟩

theorem enough (a : Stamp p) (d : 0<e) (g : matchAt (P p) w e)
    (l : r+4≤first p m e) (h : r+v+5=last p m e) :
    report (fromTick (trace p w m) r) v := by
  have u := Solo.room p e
  have z := Solo.big g.1
  have b : finish p e=date p e+6*(e+1)+2 := by unfold finish Solo.span;omega
  unfold first at l
  unfold last at h
  let j := shift p m e+(date p e-2)-r
  have f : r+j=shift p m e+(date p e-2) := by unfold j;omega
  have y := Solo.openMark a.1 g.1 g.2 (Solo.aligned a.1 g.1 g.2 (Solo.fixed a g.1 g.2))
  refine ⟨Fresh.shifted.mpr ⟨by omega,?_⟩,j,Fresh.shifted.mpr ⟨by omega,?_⟩,
    by omega,by omega,?_⟩
  · rw [show r+v=shift p m e+(finish p e+1) by omega]
    exact (matching w m d (by omega) (by omega)).mpr (Solo.closeMark a.1 g.1 g.2)
  · rw [f]
    exact (matching w m d (by omega) (by omega)).mpr y
  intro i o k
  rw [fromTick,show r+i=shift p m e+(r+i-shift p m e) by omega,
    sample w m d (by omega) (by omega)]
  by_cases t : date p e≤r+i-shift p m e
  · exact Solo.quiet g.1 g.2 _ t (by omega)
  rw [show r+i-shift p m e=date p e-2+1 by omega]
  exact y.2.2.2.2.1

end Rule30.TrackPairRead.Slice
