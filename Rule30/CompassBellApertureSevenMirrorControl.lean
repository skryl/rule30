import Rule30.CompassBellApertureSevenMirrorEdit
import Rule30.CompassBellApertureSevenReviseControl

/-!
The first transit's generated control can be changed either as one
physical cell or as one source appendant. Both interventions have
the same effect on the respective continuously checked alarms.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Duet.Loop
open PairGate (Gate eval)
open ScanHead

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def option (b : Bool) : Fin table.program.size := address 774 (Scan.binary b false)

theorem optionPhase (b : Bool) : (option b).val=259+15*b.toNat := by
  cases b <;> decide +kernel

theorem optionWidth (b : Bool) :
    (table.program.rules (option b)).length=3384+846*b.toNat := by
  cases b <;> decide +kernel

theorem alternative (b : Bool) :
    option b≠option (!b) ∧ table.program.rules (option b)≠table.program.rules (option (!b)) := by
  cases b <;> decide +kernel

variable {N : Nat} {g : Gate} {a b : Bool} {t : Nat → Nat}

theorem portIndex (u : 0<N) (t : Nat → Nat) (a b : Bool) :
    launch N a b t 0 5=t 774+relative (exponent (Duet.size N) (N+71) 774) 774
      (774+Duet.size N+(15*N+2)) (Scan.binary (!b) false) := by
  rw [launch,index,show Duet.Loop.event 0 5=774 by decide,
    show Duet.Loop.operand a b 5=(!b) by rfl,show indexAt N 0 5=15*N+1 by
      rw [indexAt,show Duet.Loop.column 5=16 by decide];omega]
  rw [show 774+Duet.size N+1+(15*N+1)=774+Duet.size N+(15*N+2) by omega]

theorem redirected (h : Timeline (Duet.initial N g a b) (Duet.size N) (N+71) (Duet.time N) t)
    (u : 14≤N) :
    let c := iterateSource CTS.next (configuration N g a b) (launch N a b t 0 5)
    let e := redirect c (option b)
    c.phase=option (!b) ∧ c.tape.head?=some true ∧
      (reports e ↔ eval g true true=true) ∧ (eval g true true=false → alive e) := by
  obtain ⟨_,x,z,q,_⟩ := h 774 (by unfold Duet.time;omega)
  have f : run (Duet.initial N g a b) 774 ↑(15*N+2:Nat)=(!b) := by
    rw [show (↑(15*N+2:Nat):Int)=Duet.Revise.site N by unfold Duet.Revise.site;omega]
    exact Duet.Revise.control (by omega) g a b
  obtain ⟨c,w,p,l,r⟩ := atFrame (supported N g a b) z (i:=15*N+2) (by omega) (by omega)
  rw [f] at w p l r
  rw [Bool.not_not,show (↑(15*N+2:Nat):Int)=Duet.Revise.site N by unfold Duet.Revise.site;omega] at l r
  have e := (q.add w).arrive 0
  rw [Nat.add_zero] at e
  have v : iterateSource CTS.next (configuration N g a b) (launch N a b t 0 5)=c := by
    rw [portIndex (by omega)]
    exact e
  dsimp only
  rw [v]
  have y := answer (Duet.Revise.outcome u g a b)
  exact ⟨p.1,p.2.1,l.trans y,fun k => r (fun h => Bool.noConfusion (k.symm.trans (y.mp h)))⟩

def Changed (N : Nat) (g : Gate) (a b value : Bool) :=
  ∃ j : Nat → Port → Nat,
    (∀ n<N,∀ p,
      let c := iterateSource CTS.next (configuration N g a b) (j n p)
      (configuration N g a b).tape.length≤j n p ∧
      Fires (726+tickAt p) (Scan.binary (Duet.Loop.operand a b p) false) c ∧
      ∀ i≤j n p,¬table.Mark (iterateSource CTS.next (configuration N g a b) i)) ∧
    (∀ n<N,∀ m<N,∀ p q,n<m ∨ n=m ∧ p<q → j n p<j m q) ∧
    let c := iterateSource CTS.next (configuration N g a b) (j 0 5)
    let e := redirect c (option b)
    c.phase=option (!b) ∧ c.tape.head?=some true ∧
      (reports e ↔ value=true) ∧ (value=false → alive e)

theorem changes (u : 14≤N) (g : Gate) (a b : Bool) :
    Changed N g a b (eval g true true) := by
  have q : ∀ i<Duet.time N,¬alarm.fires (run (Duet.initial N g a b) i) :=
    (prelude (Duet.reader g) (d:=0) (Duet.standard N a b) (Duet.information N a b).1).silent
  obtain ⟨t,x,h,_,e⟩ := timeline (supported N g a b) (Duet.time N) q
  refine ⟨launch N a b t,?_,fun n v m w p r z => inOrder h n m v w p r z,redirected h u⟩
  intro n v p
  obtain ⟨_,w,c,r⟩ := instructions h n v p
  refine ⟨c,r,?_⟩
  intro i l
  exact e.avoid (Nat.lt_of_le_of_lt l (Nat.lt_of_lt_of_le w (h.mono (limits v p).2 (Nat.le_refl _))))

theorem causal (p : Bool → Bool → Bool) :
    ∃ g : Gate, ∀ N≥14,∀ a b,
      let s := (Duet.install N g).row [a,b]
      Result s (p a b) (Duet.time N+49) ∧
      (positive N g a b ↔ p a b=true) ∧
      (p a b=false → alive (configuration N g a b)) ∧
      run s 774 (Duet.Revise.site N)=(!b) ∧
      Result (Duet.Revise.intervene N s) (p true true) (Duet.time N-774+49) ∧
      Changed N g a b (p true true) := by
  obtain ⟨g,v⟩ := Duet.every p
  refine ⟨g,?_⟩
  intro N u a b
  obtain ⟨r,q⟩ := v N a b
  refine ⟨r,(active N g a b).symm.trans (answer r),?_,?_⟩
  · intro l
    apply running (supported N g a b)
    rw [Duet.wired,l] at r
    exact r
  rw [Duet.wired]
  have e : eval g true true=p true true := q true true
  rw [←e]
  exact ⟨Duet.Revise.control (by omega) g a b,Duet.Revise.outcome u g a b,changes u g a b⟩

end Rule30.Watched.Control.Seven.Edge.Anchor
