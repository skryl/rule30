import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnPay

/-!
Two adjacent cyclic tag steps in the same orbit. The bank is fixed
by the program and initial tape length alone. The first low chooses
the slot. All later words are read at the same offsets in every slot.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

variable {p : CTS.Program} {f : Tape → Tape} {n B : Nat}

def wait (p : CTS.Program) (k : Nat) := width p*(k/radix p)

def word (x : Row) (p : CTS.Program) (B G k a : Nat) :=
  read x B G k (wait p k) (2*(a+1))

def halt (x : Row) (p : CTS.Program) (B G k : Nat) :=
  if k<width p then true else !word x p B G k 1

def phase (p : CTS.Program) (k : Nat) := rotate p (digitAt p (k%width p))

structure Complete (x : Row) (B G L k : Nat) (y : CTS.Config p) : Prop where
  first : k<width p ↔ CTS.halted y
  second : halt x p B G k=true ↔ CTS.halted (CTS.next y)
  suffix : ∀c v,y.tape=c::v →
    k/width p=number v ∧ lengthAt p L (k%width p)=v.length ∧
    digitAt p (k%width p)=digit (p:=p) y.phase c ∧ phase p k=(CTS.next y).phase.val ∧
    ∀a≤number (CTS.next y).tape,word x p B G k a=(a != number (CTS.next y).tape)

theorem early (r : Fin p.size) (b : Bool) (w : List Bool) :
    address (p:=p) r b w<width p ↔ CTS.halted (CTS.next (p:=p) ⟨r,b::w⟩) := by
  let y := CTS.next (p:=p) ⟨r,b::w⟩
  have l := small (p:=p) r b
  change radix p*number y.tape+digit (p:=p) r b<2*radix p ↔ y.tape=[]
  rw [←Tag.empty]
  have u := Tag.positive y.tape
  by_cases g : number y.tape=1
  · rw [g,Nat.mul_one];omega
  have h := Nat.mul_le_mul_left (radix p) (show 2≤number y.tape by omega)
  rw [Nat.mul_comm (radix p) 2] at h
  omega

theorem result (r : Fin p.size) (b : Bool) (w : List Bool)
    (h : Supports f n B (dividend (range p w.length) (radix p) (address (p:=p) r b w)) 0) :
    let x := original f n (program p w.length)
    let y := CTS.next (p:=p) ⟨r,b::w⟩
    let G := range p w.length
    let t := address (p:=p) r b w
    trigger x B G (radix p) t ∧
    ∀k,trigger x B G (radix p) k → Complete x B G w.length k y := by
  let x := original f n (program p w.length)
  let y := CTS.next (p:=p) ⟨r,b::w⟩
  let G := range p w.length
  let t := address (p:=p) r b w
  have v : trigger x B G (radix p) t := found (legal _ _) (wide _) h
  have l : t<width p ↔ CTS.halted y := early (p:=p) r b w
  have line (c : Bool) (d : List Bool) (e : y.tape=c::d) (a : Nat)
      (u : a≤number (CTS.next y).tape) :
      word x p B G t a=(a != number (CTS.next y).tape) := by
    have z : t/radix p+command p w.length (t%width p)+1=2*(number (CTS.next y).tape+1) :=
      (selected (p:=p) r b w c d e).2.2
    have g := received (legal _ _) (wide _) h (t/radix p) (2*(a+1))
    have eq := g (by rw [z];omega)
    rw [z] at eq
    exact eq.trans (Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne];omega))
  refine ⟨v,?_⟩
  intro k vk
  have q : k=t := unique vk v
  subst k
  refine ⟨l,?_,?_⟩
  · by_cases g : t<width p
    · have a : y.tape=[] := l.mp g
      change halt x p B G t=true ↔ CTS.halted (CTS.next y)
      rw [halt,if_pos g]
      simp [CTS.halted,CTS.next,a]
    obtain ⟨c,d,e⟩ := List.exists_cons_of_ne_nil (show y.tape≠[] from mt l.mpr g)
    change halt x p B G t=true ↔ CTS.halted (CTS.next y)
    rw [halt,if_neg g,line c d e _ (Tag.positive _)]
    simp only [Bool.not_eq_true',bne_eq_false_iff_eq,eq_comm (a:=1),Tag.empty,CTS.halted]
  intro c d e
  obtain ⟨a,z,_⟩ := selected (p:=p) r b w c d e
  refine ⟨(locate (p:=p) r b w c d e).1,a,z,?_,line c d e⟩
  change y.tape=c::d at e
  have u : y=⟨y.phase,c::d⟩ := by rw [←e]
  change phase p t=(CTS.next y).phase.val
  rw [phase,z]
  conv => rhs;rw [u]
  exact (Tag.paid (p:=p) y.phase c d).2

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
