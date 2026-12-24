import Rule30.CouplerStripeSwitchTripleGate
import Rule30.CouplerStripeSwitchTripleHold

/-! After each return of the two written bits, those same cells
deliver their complements two rays farther east in one tick. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def pair (x : Row) (t : Nat) (i : Int) := (ray x t i,ray x t (i+1))

def invert (p : Bool × Bool) := (!p.1,!p.2)

theorem assembled (m : Input) (n : Nat) :
    let x := field m
    let a := ray x 1 189
    let b := ray x 24 233
    let c := ray x 45 280
    pair x (117+14*n) 279=(a || b,a || ((!b) && c)) := by
  dsimp only [pair]
  have e := seen m
  have z := message m n
  rw [show (279:Int)+1=280 by decide,z.1,z.2,e.a,e.first,e.third]
  cases A m <;> cases B m <;> cases C m <;> decide

theorem delivered (m : Input) (n : Nat) :
    pair (field m) (300+14*n) 281=invert (pair (field m) (299+14*n) 279) := by
  have z := message m (13+n)
  rw [show 117+14*(13+n)=299+14*n by omega] at z
  change (ray (field m) (300+14*n) 281,ray (field m) (300+14*n) 282)=
    invert (ray (field m) (299+14*n) 279,ray (field m) (299+14*n) 280)
  rw [(contacts m n).2.issue,z.1,z.2]
  unfold code invert
  cases A m <;> cases B m <;> cases C m <;> decide

theorem direct {x : Row} {i : Int} {t : Nat}
    (e : ray x (t+1) (i+2)=(!ray x t i)) :
    (ray x t (i+1) || ray x t (i+2))=true := by
  rw [Carrier.advance,show i+2-2=i by omega,show i+2-1=i+1 by omega,localRule] at e
  exact (show ∀a b : Bool,(a ^^ b)=(!a) → b=true by decide) _ _ e

theorem transfer (m : Input) (n : Nat) :
    let t := 299+14*n
    let x := field m
    (ray x t 280 || ray x t 281)=true ∧ (ray x t 281 || ray x t 282)=true ∧
    ray x (t+1) 281=(!ray x t 279) ∧ ray x (t+1) 282=(!ray x t 280) := by
  have v := delivered m n
  rw [show 300+14*n=299+14*n+1 by omega] at v
  obtain ⟨a,b⟩ := Prod.mk.inj v
  exact ⟨direct (i:=279) a,direct (i:=280) b,a,b⟩

end Rule30.WriteChain.Switch.Triple
