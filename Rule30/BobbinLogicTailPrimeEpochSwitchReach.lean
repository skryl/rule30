import Rule30.BobbinLogicTailPrimeEpochSwitchBoundary
import Rule30.BobbinLogicTailPrimeEpochSwitchFixed

/-!
A single pair of finite loads reaches every higher arithmetic site.
The numbers 2h and 2h+1 have identical logical inputs above their
low bit. At each higher site, repeatedly, the old natural values
agree exactly and the next arithmetic decisions differ.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
open Readout
open Transit.Post (convert)
open Arithmetic (Unitriangular)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {s : Tape} {R : Nat → Nat} {d : Nat}

def load (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :=
  shift s i (Readout.base s R i p+4*n)

def stream (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :=
  trace (load s R i p n) R i 0

theorem finite (e : Edge s d) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :
    Edge (load s R i p n) (edgeBound d i (Readout.base s R i p+4*n)) :=
  shifted_edge e i _

theorem sample (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n t : Nat) :
    stream s R i p n t=physical s R i p (n+t) := by
  funext j
  rw [stream,direct,Split.rows,load,shifted_entry,physical,Nat.mul_add 4,
    Nat.add_zero,Nat.add_assoc]

theorem first (h : Tower s d R) (i : Nat) (p : Chain.Signs) (n : Nat) :
    let k := R (i+2)
    let a := load s R i p n
    let b := load s R i p (n+1)
    Same k a b ∧ a k≠b k := by
  let q := Readout.base s R i p+4*n
  have e := (h.level (i+2)).during (16*(2^i*q))
  have c : 16*(2^i*(Readout.base s R i p+4*(n+1)))=16*(2^i*q)+2^(4+(i+2)) := by
    rw [show Readout.base s R i p+4*(n+1)=q+4 by unfold q;omega,
      Nat.mul_add,Nat.mul_add,Nat.pow_add,Nat.pow_add 2 i]
  dsimp only [load,shift,program]
  rw [c]
  exact ⟨fun j l => (e.1 j l).symm,Ne.symm e.2⟩

/-- One input code for all loads, and one time-independent
    arithmetic code at each width. -/
theorem codes (h : Tower s d R) (i : Nat) (p : Chain.Signs) :
    let f := physical s R i p
    let tr := stream s R i p
    (Unitriangular (convert f logical) ∧
      ∀n t,convert f logical (tr n t)=logical (n+t)) ∧
    ∀m,Unitriangular (convert f (Split.content f m)) ∧
      ∀n t,convert f (Split.content f m) (tr n t)=
        Split.display m (Split.view f m (n+t)) := by
  have a := physical_digits h i p
  refine ⟨⟨convert.unit a logical_digits,fun n t => ?_⟩,
    fun m => ⟨convert.unit a (Split.content_digits _ m),fun n t => ?_⟩⟩
  · rw [sample,convert.spec a logical_digits]
  rw [sample,convert.spec a (Split.content_digits _ _)]
  rfl

theorem low_only (h : Nat) :
    logical (2*h) 0=false ∧ logical (2*h+1) 0=true ∧
    ∀j,logical (2*h) (j+1)=logical (2*h+1) (j+1) := by
  simp only [logical,Nat.testBit_zero,Nat.testBit_add_one,
    show (2*h)%2=0 by omega,show (2*h+1)%2=1 by omega,
    show (2*h+1)/2=(2*h)/2 by omega]
  simp

def Reaches (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :=
  let f := physical s R i p
  let a := stream s R i p n
  let b := stream s R i p (n+1)
  ∀m,0<m → ∃k<2^m,∃y,∀j,
    let t := k+2^m*j
    let u := fun q => Split.amount f m (n+q)
    let v := fun q => Split.amount f m (n+1+q)
    a t m=b t m ∧ a (t+1) m=a t m ∧ b (t+1) m≠b t m ∧
    u t=y+j ∧ v t=u t ∧ u (t+1)=u t ∧ v (t+1)≠v t

theorem reaches (h : Tower s d R) (i : Nat) (p : Chain.Signs) (n : Nat) :
    Reaches s R i p n := by
  let f := physical s R i p
  have a := physical_digits h i p
  intro m l
  obtain ⟨k,b,e⟩ := Split.boundary a l n
  refine ⟨k,b,Split.amount f m (n+k),fun j => ?_⟩
  let t := k+2^m*j
  have v := e j
  rw [Nat.add_assoc] at v
  have w := Split.equal_held a v
  have q : Split.amount f m (n+t)=Split.amount f m (n+k)+j := by
    unfold t
    rw [←Nat.add_assoc]
    exact congrArg Prod.snd (Split.cycle f m (n+k) j)
  dsimp only
  simp only [sample]
  rw [show n+1+t=n+t+1 by omega,
    show n+1+(t+1)=n+t+2 by omega,show n+(t+1)=n+t+1 by omega]
  exact ⟨v.1,v.1.symm,Ne.symm v.2,q,w.1.symm,w.1.symm,Ne.symm w.2⟩

theorem unbounded_reach :
    ∃d R g,Tower West.seed d R ∧ Edge West.seed d ∧ Connected West.seed R g ∧
      ∀i h,Reaches West.seed R i (g i) (2*h) := by
  obtain ⟨d,e⟩ := blank false
  obtain ⟨R,h⟩ := tower (installed false empty) e
  obtain ⟨g,c⟩ := h.connected e
  exact ⟨d,R,g,h,e,c,fun i n => reaches h i _ _⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
