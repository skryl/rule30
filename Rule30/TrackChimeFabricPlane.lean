import Rule30.TrackChimeFabricNode

/-! Place the ray network in ordinary integer space. The coordinate
formulas describe the proof invariant, not inputs to the update rule. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)
def root : Int := ↑(Sieve.rim p w)

def layer (t : Nat) (x : Int) : Layer p :=
  if x<root p w then .stock (format p w ((root p w-x).toNat+t))
  else if root p w+↑t<x then .sea
  else
    let n := (x-root p w).toNat
    .working (installed p w n (t-n))

theorem left (t : Nat) (x : Int) (e : x<root p w) :
    layer p w t x=Layer.stock (format p w ((root p w-x).toNat+t)) := by
  rw [layer,if_pos e]

theorem right (t : Nat) (x : Int) (e : root p w+↑t<x) :
    layer p w t x=Layer.sea := by
  rw [layer,if_neg (by omega),if_pos e]

theorem gateAt (t : Nat) (x : Int) (n u : Nat) (a : x=root p w+↑n) (h : t=n+u) :
    layer p w t x=Layer.working (installed p w n u) := by
  simp only [layer,if_neg (by omega : ¬x<root p w),if_neg (by omega : ¬root p w+↑t<x),
    show (x-root p w).toNat=n by omega,show t-n=u by omega]

theorem localRule (t : Nat) (x : Int) :
    update p (layer p w t (x-1)) (layer p w t x) (run (Cone.row p w) (t+1) x)=
      layer p w (t+1) x := by
  by_cases y : x<root p w
  · rw [left p w t (x-1) (by omega),left p w t x y,left p w (t+1) x y,
      show (root p w-(x-1)).toNat+t=(root p w-x).toNat+(t+1) by omega]
    rfl
  by_cases b : x=root p w
  · rw [left p w t (x-1) (by omega),gateAt p w t x 0 t (by omega) (by omega),
      gateAt p w (t+1) x 0 (t+1) (by omega) (by omega),
      show (root p w-(x-1)).toNat+t=t+1 by omega,b]
    exact renew p w t
  by_cases z : root p w+↑(t+1:Nat)<x
  · rw [right p w t (x-1) (by omega),right p w t x (by omega),right p w _ x z]
    rfl
  by_cases r : x=root p w+↑(t+1:Nat)
  · rw [gateAt p w t (x-1) t 0 (by omega) (by omega),right p w t x (by omega),
      gateAt p w (t+1) x (t+1) 0 r (by omega),r]
    exact openEast p w t
  let n := (x-root p w-1).toNat
  let u := t-(n+1)
  have g : x=root p w+↑(n+1:Nat) := by unfold n;omega
  have f : t=n+1+u := by unfold u;omega
  rw [gateAt p w t (x-1) n (u+1) (by omega) (by omega),gateAt p w t x (n+1) u g f,
    gateAt p w (t+1) x (n+1) (u+1) g (by omega),g,f]
  exact tap p w n u

theorem launch (t x : Nat) :
    trigger (layer p w t x)=Divider.source p w t x := by
  apply Bool.eq_iff_iff.mpr
  rw [Divider.position]
  by_cases v : x<Sieve.rim p w
  · rw [left p w t _ (by unfold root;omega)]
    change false=true ↔ _
    constructor
    · intro h;contradiction
    rintro ⟨j,n,l,r,_⟩;omega
  by_cases y : Sieve.rim p w+t<x
  · rw [right p w t _ (by unfold root;omega)]
    change false=true ↔ _
    constructor
    · intro h;contradiction
    rintro ⟨j,n,l,r,_⟩;omega
  let n := x-Sieve.rim p w
  let u := t-n
  have h : (x:Int)=root p w+↑n := by unfold root n;omega
  have e : t=n+u := by unfold u n;omega
  rw [gateAt p w t x n u h e]
  change sound p w n u=true ↔ _
  rw [sent]
  unfold root at h
  constructor
  · rintro ⟨j,d,g⟩
    exact ⟨j,n,by omega,by omega,g⟩
  rintro ⟨j,m,f,r,g⟩
  rw [show m=n by omega] at g
  exact ⟨j,by omega,g⟩

end Rule30.TrackChime.Fabric
