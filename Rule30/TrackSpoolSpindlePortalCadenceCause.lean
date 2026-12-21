import Rule30.TrackSpoolSpindlePortalCadenceRun

/-!
Flip only the gate's output at age three. The next instruction
keeps the inverted result and the original mode and paired operands.
At the second boundary a different storage cell changes exactly when
the two original paired operands differed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence

variable {x : Row} {j : Int} {s : State} {k n : Nat}

def experiment (x : Row) (j : Int) : Row := fun z=>
  let y := Ruler.frame x 3
  if z=j-43 then !(y z) else y z

theorem edit (x : Row) (j z : Int) :
    experiment x j z≠Ruler.frame x 3 z ↔ z=j-43 := by
  by_cases e : z=j-43 <;> simp [experiment,e]

theorem same (x : Row) (j : Int) (t : Nat) :
    ∀z,j<z → Ruler.frame (experiment x j) t z=Ruler.frame x (3+t) z := by
  intro z l
  rw [Ruler.add]
  exact Ruler.same (a:=j+1) (fun i a=>by rw [experiment,if_neg (by omega)]) t z (by omega)

theorem Holds.edit (h : Holds x j s) (g : Drives x j pulse.reverse) :
    Store (experiment x j) j (changed s) := by
  intro i l
  rw [changed,Nat.testBit_xor,Nat.testBit_two_pow,experiment]
  rw [h.early g i l]
  by_cases p : i=43
  · subst i;rw [if_pos (by omega),decide_eq_true (by decide),Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem Holds.trial (h : Holds x j s) (g : Drives x j pulse.reverse) :
    Holds (Ruler.frame (experiment x j) 12) j (other s) := by
  have z := g.split.2.same (y:=experiment x j) (by
    intro i l;unfold experiment;dsimp only;rw [if_neg (by omega)])
  have e := (h.edit g).sweep z
  rw [List.reverse_reverse] at e
  exact e.width (table s).2.2.2.2.2.2.2

theorem Holds.consequence (h : Holds x j s) (g : Drives x j pulse.reverse)
    (u : Drives (Ruler.frame x 15) j pulse.reverse) :
    let y := experiment x j
    Ruler.frame y 12 (j-43)=(!result s) ∧
    Ruler.frame y 12 (j-41)=(next s).a ∧ Ruler.frame y 12 (j-42)=(next s).b ∧
    Ruler.frame y 15 (j-43)=(!Ruler.frame x 18 (j-43)) ∧
    Ruler.frame x 30 (j-44)=(s.d ^^ (if s.useOr then s.a && s.b else !(s.a && s.b))) ∧
    Ruler.frame y 27 (j-44)=(Ruler.frame x 30 (j-44) ^^ (s.a ^^ s.b)) := by
  have a := h.trial g
  have v := u.same (same x j 12)
  have b := h.advance g
  have t := (a.advance v).read.2.2.2.2
  have z := (b.advance u).read.2.2.2.2
  have r := a.value v
  have p := b.value u
  rw [←Ruler.add] at t z r p
  dsimp only
  rw [show 27=12+15 by decide,t,show 30=15+15 by decide,z]
  exact ⟨a.read.2.2.2.1,a.read.2.1,a.read.2.2.1,
    r.trans ((pair s).2.2.trans (congrArg Bool.not p.symm)),(pair s).1,(pair s).2.1⟩

theorem Holds.causal (h : Holds x j s) (g : Beats x j n) (u : k+1<n) :
    let a := states s k
    let y := experiment (Ruler.frame x (15*k)) j
    Ruler.frame y 12 (j-43)=(!result a) ∧
    Ruler.frame y 15 (j-43)=(!Ruler.frame x (15*k+18) (j-43)) ∧
    Ruler.frame y 27 (j-44)=(Ruler.frame x (15*k+30) (j-44) ^^ (a.a ^^ a.b)) := by
  have d := g (k+1) u
  rw [Nat.mul_succ,Ruler.add] at d
  have p := (h.later g (show k≤n by omega)).consequence (g k (by omega)) d
  rw [Ruler.add x (15*k) 18,Ruler.add x (15*k) 30]
  exact ⟨p.1,p.2.2.2.1,p.2.2.2.2.2⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
