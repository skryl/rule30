import Rule30.PentaPitchWireLine

/-! Preload the return arm itself with a finite list of bits.
There is one initial wire state and no subsequent external load. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

def preload (D N : Nat) (a : Bits) (n : Int) :=
  let j := n.toNat/(21*D)
  if j<N ∧ n=↑(21*(D*j)) then a j else false

def installed (D N : Nat) (a : Bits) : State :=
  { initial D with back := preload D N a }

def loaded (D N : Nat) (a mask : Bits) (x : Film) : Nat → State
  | 0 => installed D N a
  | t+1 => step (delay D N) mask (x t) (loaded D N a mask x t)

def loadedValue (D N : Nat) (a mask : Bits) (x : Film) (m : Nat) :=
  (loaded D N a mask x (39*m)).back (contact m)

def watch (D N : Nat) (a mask : Bits) (x : Film) (t : Nat) :=
  (loaded D N a mask x t).back (↑(delay D N)-1)

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (a mask : Bits) (x : Film)

theorem other (D N t : Nat) :
    (loaded D N a mask x t).train=(state D N mask x t).train ∧
    (loaded D N a mask x t).first=(state D N mask x t).first ∧
    (loaded D N a mask x t).hold=(state D N mask x t).hold ∧
    (loaded D N a mask x t).east=(state D N mask x t).east := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    simp only [loaded,state,step,departure,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    trivial

theorem unaltered (D N t j : Nat) :
    departure mask (x t) (loaded D N a mask x t) j=
      departure mask (x t) (state D N mask x t) j := by
  obtain ⟨u,v,w,_⟩ := other a mask x D N t
  rw [departure,departure,u,v,w]

include d

theorem initialized (N : Nat) (n : Int) :
    preload D N a n=true ↔ ∃j,j<N ∧ a j=true ∧ n=↑(21*(D*j)) := by
  simp only [preload]
  constructor
  · split
    · rename_i v
      exact fun b => ⟨_,v.1,b,v.2⟩
    simp
  rintro ⟨j,l,b,rfl⟩
  have e : 0<21*D := by omega
  rw [show (↑(21*(D*j):Nat):Int).toNat=21*(D*j) by omega,←Nat.mul_assoc,Nat.mul_div_cancel_left _ e,
    if_pos ⟨l,by rw [Nat.mul_assoc]⟩,b]

theorem below (N : Nat) (n : Int) (e : ↑(delay D N)-1≤n) :
    preload D N a n=false := by
  cases b : preload D N a n
  · rfl
  obtain ⟨j,l,_,f⟩ := (initialized d _ _ _).mp b
  have y := Nat.mul_le_mul_left D (show j+1≤N by omega)
  rw [Nat.mul_succ] at y
  unfold delay at e;omega

theorem split (N t : Nat) (n : Int) (l : n<↑(delay D N)) :
    (loaded D N a mask x t).back n=
      ((state D N mask x t).back n || preload D N a (n+↑t)) := by
  induction t generalizing n with
  | zero =>
    simp [loaded,installed,state,initial]
  | succ t ih =>
    simp only [loaded,state,step,unaltered]
    by_cases b : n+1<↑(delay D N)
    · rw [if_pos b,if_pos b,ih _ b,show n+1+↑t=n+↑(t+1) by omega]
    rw [if_neg b,if_neg b,below d _ _ _ (by omega),Bool.or_false]

end Rule30.Penta.Pitch.Wire.Train
