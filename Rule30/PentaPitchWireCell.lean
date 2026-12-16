import Rule30.PentaPitchWireHold

/-! The western channel has exactly one data bit at every site.
The clock shape and the reflection distance are installation data.
The step uses neither a time index nor any size parameter D. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

structure State where
  train : Track
  first : Track
  hold : Bits
  east : Nat → Fin 17 → Bool
  back : Row

def initial (D : Nat) : State :=
  ⟨paint (21*D) 0,paint 0 0,fun _ => false,fun _ _ => false,fun _ => false⟩

def departure (mask : Bits) (x : Row) (s : State) (j : Nat) :=
  let i := pin j
  (s.hold j && s.train 0 i) || (s.first 0 i && western mask i && x i)

def step (L : Nat) (mask : Bits) (x : Row) (s : State) : State :=
  let f := departure mask x s
  let h := fun j => (s.hold j && !s.train 0 (pin j)) || s.east j 16
  let a := fun j => fun i : Fin 17 =>
    if i.val=0 then f (j+1) else s.east j ⟨i.val-1,by omega⟩
  let b := fun n : Int =>
    if n+1<↑L then s.back (n+1) else decide (n+1=↑L) && f 0
  ⟨next s.train,next s.first,h,a,b⟩

def state (D N : Nat) (mask : Bits) (x : Film) : Nat → State
  | 0 => initial D
  | t+1 => step (delay D N) mask (x t) (state D N mask x t)

def value (D N : Nat) (mask : Bits) (x : Film) (m : Nat) :=
  (state D N mask x (39*m)).back (contact m)

structure Correct (D N : Nat) (mask : Bits) (x : Film) (t : Nat) (s : State) : Prop where
  color : s.train=paint (21*D) t
  lead : s.first=paint 0 t
  hold : ∀j,s.hold j=true ↔ waiting D N mask x t j
  east : ∀j i,s.east j i=wire D N mask x t (flight D N j i.val)
  back : ∀n<↑(delay D N),s.back n=wire D N mask x t n

theorem start (D N : Nat) (mask : Bits) (x : Film) :
    Correct D N mask x 0 (initial D) := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro j;simp [initial,waiting,wire]

theorem markerAt (t j : Nat) : paint 0 t 0 (pin j)=true ↔ t=send j := by
  rw [paint,lit]
  constructor
  · rintro ⟨k,q,a,b⟩
    have f : k=↑j := by unfold pin at a;omega
    subst k;simp at b;unfold send;omega
  rintro e
  exact ⟨j,0,by unfold pin;omega,by unfold send at e;omega⟩

theorem probe {D : Nat} (d : 3≤D) (N : Nat) (mask : Bits) (x : Film) (t j : Nat) :
    inject D N mask (here t) (x t) (index D N j)=
    (paint 0 t 0 (pin j) && western mask (pin j) && x t (pin j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [sends d,Bool.and_eq_true,Bool.and_eq_true,markerAt,static]
  constructor
  · rintro ⟨k,u,rfl,v⟩
    have w := congrArg (site D N) v
    rw [atPin d,atPin d] at w
    have e : k=j := by unfold pin at w;omega
    subst k
    exact ⟨⟨rfl,(Bool.and_eq_true _ _).mp u |>.1⟩,(Bool.and_eq_true _ _).mp u |>.2⟩
  rintro ⟨⟨rfl,u⟩,v⟩
  exact ⟨j,by simp [voltage,u,v],rfl,rfl⟩

end Rule30.Penta.Pitch.Wire.Train
