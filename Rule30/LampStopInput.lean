import Rule30.LampStopOperand
import Rule30.LampStopPath

/-!
The three inputs can be set independently on a comparison copy. The
gate computes its full truth table in place and preserves the physical
head. The arm at j+32 selects the use of site j+33 on tick nine or ten.
-/
namespace Rule30.LampStop.Operand
open Packet Quick.Seven.Library.Steer Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

variable {x y : Row} {j : Int} {w : Nat}

/-- Any eastern continuation at row nine supplies the operands directly. -/
theorem evaluate (h : Ready x j w) (miss : trigger w=false)
    (same : ∀ k<j+32, y k=run x 9 k) :
    (∀ k<j+31, run y 2 k=run x 11 k) ∧
    run y 2 (j+31)=leftBit (y (j+32)) (y (j+33)) ∧
    run y 2 (j+32)=rightBit (y (j+32)) (y (j+33)) (y (j+34)) := by
  obtain ⟨a,b,c⟩ := ninth h
  have p (k : Int) (l : k≤j+31) : step y k = run x 10 k := by
    rw [run,step,step,same _ (by omega),same _ (by omega)]
    by_cases q : k=j+31
    · rw [q,c]
      simp [localRule]
    rw [same _ (by omega)]
  have s (k : Int) (l : k<j+31) : run y 2 k = run x 11 k := by
    change step (step y) k=step (run x 10) k
    rw [step,p _ (by omega),p _ (by omega),p _ (by omega)]
    rfl
  have m : step y (j+29)=true := by
    rw [p _ (by omega),run,step,show j+29-1=j+28 by omega,show j+29+1=j+30 by omega,a,b]
    simp [localRule]
  have r : step y (j+31)=false := (p _ (by omega)).trans (gate h miss).leftBefore
  have u : step y (j+30)=false := by
    have z := (h.next miss).head.word 29 (by decide)
    rw [show j+1+↑(29:Nat)=j+30 by omega,show cruise.testBit 29=true by decide,
      ←s _ (by omega)] at z
    change true=step (step y) (j+30) at z
    rw [step,show j+30-1=j+29 by omega,show j+30+1=j+31 by omega,m,r] at z
    exact (show ∀ v,true=localRule true v false → v=false by decide) _ z
  have z : step y (j+32)=leftBit (y (j+32)) (y (j+33)) := by
    rw [step,show j+32-1=j+31 by omega,show j+32+1=j+33 by omega,same _ (by omega),c]
    simp [localRule,leftBit]
  refine ⟨s,?_,?_⟩
  · change step (step y) (j+31)=_
    rw [step,show j+31-1=j+30 by omega,show j+31+1=j+32 by omega,u,r,z]
    simp [localRule]
  change step (step y) (j+32)=_
  rw [step,show j+32-1=j+31 by omega,show j+32+1=j+33 by omega,r,z,
    step,show j+33-1=j+32 by omega,show j+33+1=j+34 by omega]
  simp [localRule,rightBit]


def put (u : Row) (j : Int) (b : Bool) : Row :=
  fun k => if k=j+33 then b else u k

def resume (x : Row) (j : Int) (b : Bool) :=
  run (put (run x (date x j)) j b) (11-date x j)

theorem ordinary (x : Row) (j : Int) : resume x j (veto x j)=run x 11 := by
  have e : put (run x (date x j)) j (veto x j) = run x (date x j) := by
    funext i
    rw [put,veto]
    split
    · congr 1;omega
    rfl
  have a := slots x j
  rw [resume,e,←run_add, Nat.add_sub_of_le (by omega)]

theorem control (h : Ready x j w) (miss : trigger w=false) (b : Bool) :
    (∀ i<j+31, resume x j b i=run x 11 i) ∧
    resume x j b (j+31)=(!arm x j && !b) ∧
    resume x j b (j+32)=(!arm x j || b) := by
  cases e : arm x j with
  | false =>
    rw [resume,date,e,if_neg (by decide)]
    have p := evaluate h miss (y:=put (run x 9) j b)
      (fun k l => by rw [put,if_neg (by omega)])
    have a : run x 9 (j+32)=false := e
    refine ⟨p.1,?_,?_⟩
    · rw [p.2.1,put,put,if_neg (by omega),if_pos rfl,leftBit,a]
      simp
    rw [p.2.2,put,put,put,if_neg (by omega),if_pos rfl,rightBit,leftBit,a]
    cases b <;> simp
  | true =>
    have g := gate h miss
    have b1 : run x 9 (j+32)=true := e
    have a : run x 11 (j+31)=false := by
      rw [g.first,g.rightBefore,leftBit,b1]
      simp
    let z := put (run x 10) j b
    have same (i : Int) (l : i<j+33) : z i=run x 10 i := if_neg (by omega)
    have keeps (i : Int) (l : i≤j+31) : step z i=run x 11 i := by
      rw [step,same _ (by omega),same _ (by omega),same _ (by omega)]
      rfl
    have r : run x 10 (j+32)=false := g.first.symm.trans a
    rw [resume,date,e,if_pos rfl]
    refine ⟨fun i l => keeps i (by omega),(keeps _ (by omega)).trans a,?_⟩
    change step z (j+32)=_
    rw [step,show j+32-1=j+31 by omega,show j+32+1=j+33 by omega,
      same _ (by omega),same _ (by omega),g.leftBefore,r,show z (j+33)=b by simp [z,put]]
    simp [localRule]

theorem closes (h : Ready x j w) (miss : trigger w=false) :
    Present (resume x j true) (j+1) true := by
  obtain ⟨s,p,q⟩ := control h miss true
  simp only [Bool.not_true,Bool.and_false,Bool.or_true] at p q
  have a : Has (resume x j true) (j+1) 30 cruise :=
    fun i hi => ((h.next miss).head.word _ hi).trans (s _ (by omega)).symm
  have b : Has (resume x j true) (j+1+↑(30:Nat)) 2 2 := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [show j+1+↑(30:Nat)+↑(0:Nat)=j+31 by omega,p]
      decide
    rw [show j+1+↑(30:Nat)+↑(1:Nat)=j+32 by omega,q]
    decide
  exact ⟨fun i hi => (s i (by omega)).trans ((h.next miss).head.rail i hi),a.append b⟩

theorem natural (h : Ready x j w) (miss : trigger w=false) :
    Locked (run x 11) (j+1) ↔ veto x j=true := by
  obtain ⟨_,p,q⟩ := control h miss (veto x j)
  rw [ordinary] at p q
  rw [Locked,show j+1+30=j+31 by omega,show j+1+31=j+32 by omega,p,q]
  cases arm x j <;> cases veto x j <;> decide

theorem low (h : Ready x j w) (miss : trigger w=false)
    (can : heard (run x 11)) (far : 19≤j) : veto x j=false :=
  Bool.eq_false_iff.mpr fun on => silent
    (locked (h.next miss) ((natural h miss).mpr on)) (by omega) can

/-- In the permanent mode both dates give a high, regardless of the
unrestricted continuation beyond the marker. -/
theorem raised (h : Present x j true) :
    run x 9 (j+33)=true ∧ run x 10 (j+33)=true := by
  have a := Cone.sound (t:=9) (m:=25) h.window (by decide +kernel) 24 (by decide)
  have b := Cone.sound (t:=10) (m:=24) h.window (by decide +kernel) 23 (by decide)
  rw [show j+↑(9:Nat)+↑(24:Nat)=j+33 by omega] at a
  rw [show j+↑(10:Nat)+↑(23:Nat)=j+33 by omega] at b
  rw [←a,←b]
  decide

end Rule30.LampStop.Operand
