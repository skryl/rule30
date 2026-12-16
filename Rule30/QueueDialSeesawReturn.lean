import Rule30.QueueDialSeesawGate

/-! Every contact returns to a valid phase. The four unedited phases remain distinct. The diagnostic phases are recorded separately. -/
namespace Rule30.Penta.Dial.Seesaw
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed


def index (a b d e : Bool) := 8*a.toNat+4*b.toNat+d.toNat+2*e.toNat

def phase (a b d e : Bool) : Digit :=
  [3,0,4,3,4,1,4,4,0,4,4,4,1,4,0,4][index a b d e]!

def paths (a b d e : Bool) : Dense.Steps := [
  [(10,"31333"),(11,"31333")],
  [(10,"31333"),(10,"31333")],
  [(11,"31333"),(14,"13333")],
  [(11,"31333"),(8,"31333")],
  [(13,"13333"),(14,"31333")],
  [(14,"13333"),(15,"13333")],
  [(13,"31333"),(12,"13333")],
  [(11,"13333"),(11,"33331")],
  [(12,"13333"),(13,"13333")],
  [(10,"33313"),(9,"13333")],
  [(7,"33133"),(9,"31333")],
  [(11,"13333"),(14,"13333")],
  [(9,"13333"),(10,"13333")],
  [(11,"13333"),(14,"13333")],
  [(11,"13333"),(11,"13333")],
  [(9,"13333"),(9,"13333")]][index a b d e]!

def valid (a b d e : Bool) : Dense.Steps → Bool
  | (n,p)::ps =>
    let z := joined a b d e
    let l := Stride.parse p
    (elapsed l == 13) && checkSteps (evolve z 13) n (18+width a b) z l &&
      Five.check (phase a b d e) [140453] ps n (evolve z 13)
  | _ => false

theorem checked (a b d e : Bool) : valid a b d e (paths a b d e)=true := by
  decide +revert +kernel

def finish (z : Row) := Recurrent.frame (gate.turn z) 1

private theorem restore {ps : Dense.Steps} (h : Contact x y a b) (d e : Bool)
    (p : valid a b d e ps=true) :
    Held (finish (touch x d e)) y (phase a b d e) := by
  match ps with
  | [] => contradiction
  | (n,w)::qs =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at p
    obtain ⟨⟨l,v⟩,r⟩ := p
    obtain ⟨g,f⟩ := source h d e
    have k := Stride.sound g v
    rw [l] at k
    have t : Has (gate.turn (touch x d e)) 0 n (evolve (joined a b d e) 13) := by
      intro i hi
      rw [k i hi,Op.turn]
      change run _ 13 (-18+↑(13:Nat)+↑i)=run _ 13 (0+↑i+↑(13:Nat)-↑(18:Nat))
      congr 1 <;> omega
    exact Five.run_all (qs:=[140453]) (ps:=qs) (by decide +kernel) f t r

theorem continued (h : Contact x y a b) (d e : Bool) :
    Held (finish (touch x d e)) y (phase a b d e) := restore h d e (checked a b d e)

theorem aligned (x : Row) : finish (spread.turn x)=stepBy x 1 := by
  funext i
  change run (fun j => run (fun k => run x 13 (k+13-20)) 13 (j+13-18))
    13 (i-6)=run x 39 (i-18)
  simp only [show ∀a:Int,a+13-20=a-7 by intro;omega,show ∀a:Int,a+13-18=a-5 by intro;omega]
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add,show i-6-5-7=i-18 by omega]

theorem block (h : Held x (deck y) (Quint.encode a b)) :
    Held (stepBy x 1) y (phase a b false false) := by
  rw [←aligned]
  exact continued (openPin h) false false

end Rule30.Penta.Dial.Seesaw
