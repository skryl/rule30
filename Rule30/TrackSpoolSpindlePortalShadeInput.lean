import Rule30.TrackSpoolSpindlePortalShadeHalfRun
import Rule30.TrackSpoolSpindlePortalContactProgram

/-!
Install the divider after any legal finite Restart script. The full
input row may be cut off two cells into the following data. The
incoming selector remains a single independent literal at −2.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v : List Op} {a : Bool}

def boot (v : List Op) (a b c : Bool) : Tape :=
  Rec.concat (fun i=>decide (i=2) && a) 3 (Contact.body v
    (load false (data b c (fun _=>false))))
def extent (v : List Op) := Board.cut v+91
def seed (v : List Op) (a b c : Bool) :=
  RingScan.row (fun i=>if i<extent v then boot v a b c i else false)
def readyAt (v : List Op) (a : Bool) := Restart.delay v+base (Board.count v a)
def probe (v : List Op) (a b c : Bool) (t j : Nat) :=
  Rule30.run (seed v a b c) (readyAt v a+t) (↑(readyAt v a+t:Nat)-↑(Board.cut v+j:Nat))

theorem input (v : List Op) (a a' b c : Bool) :
    seed v a b c (-2)=a ∧ ∀z,z≠ -2 → seed v a b c z=seed v a' b c z := by
  constructor
  · have h : 2<extent v := by unfold extent;omega
    change (if 2<extent v then boot v a b c 2 else false)=a
    simp [h,boot,Rec.concat]
  intro z h
  have u : (-z).toNat≠2 := by omega
  simp [seed,RingScan.row,boot,Rec.concat,u]

theorem clipped (v : List Op) (a b c : Bool) (z : Int) (l : z≤ -↑(extent v) ∨ 0<z) :
    seed v a b c z=false := by
  rw [seed,RingScan.row]
  split
  · rfl
  rw [if_neg (by omega)]

theorem wired (h : Restart.Valid v (0,a)) (b c : Bool) :
    let x := steps (boot v a b c) (Restart.delay v)
    let n := Board.cut v
    2≤n ∧ Primed x n pulse (15*Board.count v a) (Turn.lead (Board.marker v a)) ∧
    drop x n=load false (data b c (fun _=>false)) := by
  have t : drop (boot v a b c) (2+1)=Contact.body v (load false (data b c (fun _=>false))) :=
    Rec.tail ..
  unfold Contact.body at t
  obtain ⟨q,e⟩ := Renew.release (by decide) t
  rw [show boot v a b c 2=a by simp [boot,Rec.concat]] at q
  have p := Restart.execute ⟨by decide,q,e⟩ h
  dsimp only
  rw [Restart.delay,steps_add]
  exact p

theorem physical (v : List Op) (a b c : Bool) (t : Nat) {j : Nat} (l : j≤90) :
    steps (steps (boot v a b c) (Restart.delay v)) (base (Board.count v a)+t)
      (Board.cut v+j)=probe v a b c t j := by
  have h : ∀z, -↑(extent v)<z → RingScan.row (boot v a b c) z=seed v a b c z := by
    intro z p
    unfold seed RingScan.row
    split
    · rfl
    dsimp only
    rw [if_pos (by change (-z).toNat<extent v;unfold extent at *;omega)]
  have g := Ruler.same (a:=-↑(extent v)+1) (fun z p=>h z (by omega)) (readyAt v a+t)
    (-↑(Board.cut v+j:Nat)) (by unfold extent;omega)
  rw [←steps_add,←Nat.add_assoc]
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add]
  rw [Ruler.frame,Ruler.frame,Int.add_comm _ (↑(readyAt v a+t:Nat)),←Int.sub_eq_add_neg] at g
  exact g

theorem observed (h : Restart.Valid v (0,a)) (b c : Bool) :
    let i := Board.count v a
    let y := probe v a b c
    y 0 89=b ∧ y 0 90=digit i c ∧ y 1 87=odd i ∧ y 1 88=false ∧
    y 3 89=(b ^^ odd i) ∧ y 3 90=result i b c := by
  obtain ⟨l,t,g⟩ := wired h b c
  have z := (view l t g).2
  dsimp only
  simp only [←physical v a b c 0 (show 89≤90 by decide),
    ←physical v a b c 0 (show 90≤90 by decide),
    ←physical v a b c 1 (show 87≤90 by decide),
    ←physical v a b c 1 (show 88≤90 by decide),
    ←physical v a b c 3 (show 89≤90 by decide),←physical v a b c 3 (show 90≤90 by decide)]
  exact z

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
