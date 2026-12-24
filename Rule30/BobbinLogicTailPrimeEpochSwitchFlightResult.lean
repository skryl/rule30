import Rule30.BobbinLogicTailPrimeEpochSwitchFlightReturn

/-! From one live input difference, cross an arbitrary threshold,
then run an arbitrary finite strip of conditional writes. The crossing
date and ray are independent of the strip. Only the initial contents
strictly beyond the arrival ray are used for programming. -/

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
open WriteChain (Wave Landing Commands Path)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option Elab.async false

variable {a b x y : Tape} {pin cap bound r s n : Nat} {es : List WriteChain.Event}

/-- Blank-ended programs are themselves two finite installations
differing only on the same physical pin as the source. -/
theorem literal (h : Literal a b pin cap) (hp : 7≤pin) (hr : pin≤r) :
    Literal (supply a b r s n x y empty false) (supply a b r s n x y empty true)
      pin (r+2*n+1) := by
  have head (c : Bool) : Same 7 (supply a b r s n x y empty c) (choose a b c) :=
    fun _ l => if_pos (by omega)
  constructor
  · rw [supply,supply,if_pos hr,if_pos hr]
    exact h.pin
  · intro j hj
    by_cases l : j≤r
    · rw [supply,supply,if_pos l,if_pos l]
      exact h.only _ hj
    exact sameInput _ (by omega)
  · omega
  · intro j hj
    rw [show j=r+2*n+1+(j-(r+2*n+1)) by omega,free,free]
    exact ⟨rfl,rfl⟩
  · rw [read_same (head false)]
    exact h.left
  · rw [read_same (head true)]
    exact h.right

structure Script (w : Wave) (pin : Nat) (es : List WriteChain.Event) (r s n : Nat)
    (sign : Bool) (x y : Tape) : Prop where
  path : Path w pin es ⟨r,s⟩
  instructions : Commands w r s n x y
  values : ∀c i, i≤n →
    w c (s+i) (r+2*i) = WriteChain.result (c ^^ sign) x y i
  extended : ∀i, i≤n → (∀j, j<i → x j=false) →
    ∃z, z.length=es.length+i ∧ Path w pin z ⟨r+2*i,s+i⟩

/-- Repeating the whole causal path takes no intervention. At each
step the following selector and data depend on the encoded strip,
and the live input to the gate is the preceding physical result. -/
theorem programmed (h : Landing (wave a b) pin bound es r s) (l : 1≤r) :
    ∃sign, ∀n x y tail k,
      Script (session (play a b r s n x y tail) r n k) pin es r s n sign x y := by
  let sign := wave a b false s r
  have v (c : Bool) : wave a b c s r=(c ^^ sign) := by
    cases c
    · exact (Bool.false_xor _).symm
    exact (show ∀x y : Bool,x≠y → y=(true ^^ x) by decide) _ _ h.path.written
  refine ⟨sign,fun n x y tail k => ?_⟩
  let w := session (play a b r s n x y tail) r n k
  obtain ⟨p,q,z⟩ := sessionReady (x:=x) (y:=y) (n:=n) (tail:=tail) h l k
  refine ⟨p,z,?_,z.path (sessionFollows _) p⟩
  intro c i hi
  rw [z.compute (sessionFollows _) c i hi,q,v]

/-- One pair supplies arbitrarily distant landings. A chosen landing
accepts every finite program through a common suffix encoding. A
different program generally gives a different finite patch. -/
theorem arbitrary :
    ∃d R g, Tower West.seed d R ∧ Connected West.seed R g ∧
    ∀i, ∃a b pin cap, Literal a b pin cap ∧ R (i+2)≤pin ∧
    ∀bound, pin<bound → ∃es r s sign, Landing (wave a b) pin bound es r s ∧
      (∀n x y, Literal (supply a b r s n x y empty false)
        (supply a b r s n x y empty true) pin (r+2*n+1)) ∧
      ∀n x y tail k,
        Script (session (play a b r s n x y tail) r n k) pin es r s n sign x y := by
  obtain ⟨d,e⟩ := blank false
  obtain ⟨R,h⟩ := tower (installed false empty) e
  obtain ⟨g,c⟩ := h.connected e
  refine ⟨d,R,g,h,c,fun i => ?_⟩
  obtain ⟨a,b,pin,cap,l,p,arr⟩ := arrivals h e i (g i)
  have m : 7≤R (i+2) := h.low ▸ h.order (Nat.zero_le _)
  refine ⟨a,b,pin,cap,l,p,fun bound hi => ?_⟩
  obtain ⟨es,r,t,q⟩ := arr bound hi
  obtain ⟨z,j,f⟩ := WriteChain.landing (Fixed.follows _ _) l.given (l.away (by omega)) q
  have b0 := f.range.1
  obtain ⟨sign,u⟩ := programmed f (by omega)
  exact ⟨z,j,t+1,sign,f,fun _ _ _ => literal l (by omega) (by omega),u⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
