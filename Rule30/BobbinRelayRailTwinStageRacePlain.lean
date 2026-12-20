import Rule30.BobbinRelayRailTwinStageRaceFive

/-!
A live input starts a front on homogeneous stock. Every additional
713 rays contribute 33 or 34 pulses according to that same bit. No
later change to the instruction word is needed to expose a first low.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Plain

def rate (u : Bool) := if u then 33 else 34
def lift (u : Bool) (m : Nat) := rate u*m

variable {x : Tape} {n m r : Nat}

theorem next : tail=Rec.concat (word false) 713 tail := (Stage.fixed (l:=713) minus 1).symm

theorem traceAt (hn : 2≤n) (d : drop x (n+1)=supply 0) (m : Nat) :
    Primed (steps x 4) (n+20+713*m) pulse (15*lift (x n) m) (Turn.lead (!x n)) ∧
    drop (steps x 4) (n+20+713*m)=tail := by
  induction m with
  | zero =>
    simp only [lift,Nat.mul_zero,Nat.add_zero]
    exact Renew.release (s:=tail) (o:=.flip) hn d
  | succ m ih =>
    have e := one (by omega) ih.1 (ih.2.trans next)
    have z (u : Bool) : lift u (m+1)=lift u m+gain false (!u) := by
      cases u <;> simp [lift,rate,gain,Nat.mul_succ]
    rw [Nat.mul_succ,←Nat.add_assoc,z]
    exact e

theorem read (hn : 2≤n) (d : drop x (n+1)=supply 0) (l : r≤lift (x n) m) :
    steps x (4+15*r) (n+19+713*m)=(r != lift (x n) m) := by
  have f := AndWave.exactFront (traceAt hn d m).1
  rw [show n+20+713*m=n+19+713*m+1 by omega] at f
  have q := forward_sample f l
  rw [run_eq] at q
  rw [steps_add]
  exact q

theorem remaining (hn : 2≤n) (d : drop x (n+1)=supply 0)
    (p : 0<r) (l : r≤lift (x n) m) :
    Primed (steps x (4+15*r)) (n+20+713*m) pulse
      (15*(lift (x n) m-r)) (Turn.lead (!x n)) := by
  rw [steps_add]
  apply consume p
  rw [Nat.sub_add_cancel l]
  exact (traceAt hn d m).1

theorem literal (hn : 2≤n) (d : drop x (n+1)=supply 0) :
    drop x (n+20)=Repeat.unscan (pulse.take 4) tail ∧ Repeats x (n+20) 713 := by
  have pre (m : Nat) : drop x (n+20+713*m)=Repeat.unscan (pulse.take 4) tail := by
    obtain ⟨a,e⟩ := traceAt hn d m
    rw [←e,Repeat.before,a.incoming,Repeat.unpacked]
  exact ⟨pre 0,periodic_from ((pre 1).trans (pre 0).symm)⟩

end Plain
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
