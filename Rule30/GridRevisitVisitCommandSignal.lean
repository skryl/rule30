import Rule30.GridRevisitVisitCommandClock

/-!
Translate the input so the right-moving observation starts at site
zero, independently of all operands. The first three zeros identify
completion. Exactly 32 ticks after their last zero the gate response
is six places behind this line. No instruction count enters the test.
-/
namespace Rule30.Grid.Revisit.Visit.Command
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {u : Opcode} {t : Nat}

def aligned (i a : Nat) (u : Opcode) : Row :=
  fun j => row (board i a u) (j-↑(atRay i-1:Nat))

def seen (y : Row) (t : Nat) :=
  Rule30.run y t ↑t

def silence (y : Row) (t : Nat) :=
  seen y t=false ∧ seen y (t+1)=false ∧ seen y (t+2)=false

def First (y : Row) (t : Nat) :=
  silence y t ∧ ∀s<t,¬silence y s

def readout (y : Row) (t : Nat) :=
  Rule30.run y (t+34) (↑(t+34:Nat)-6)

theorem translate (i a : Nat) (u : Opcode) (t : Nat) (j : Int) :
    Rule30.run (aligned i a u) t j=
      Rule30.run (row (board i a u)) t (j-↑(atRay i-1:Nat)) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show j-1-↑(atRay i-1:Nat)=j-↑(atRay i-1:Nat)-1 by omega,
      show j+1-↑(atRay i-1:Nat)=j-↑(atRay i-1:Nat)+1 by omega]

theorem next (i a : Nat) (u : Opcode) (l : t≤165+12*i) :
    seen (aligned i a u) t=(rhythm t && decide (t<165+12*i)) := by
  rw [seen,translate]
  have e := pulse i a u l
  rw [←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add] using e

theorem live3 (t : Nat) : (rhythm t || rhythm (t+1) || rhythm (t+2))=true := by
  have e : ∀r : Fin 12,(rhythm r || rhythm (r.val+1) || rhythm (r.val+2))=true :=
    by decide +kernel
  have f := e ⟨t%12,by omega⟩
  simp only [rhythm,Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega,
    show (t%12+2)%12=(t+2)%12 by omega] at f
  exact f

theorem earliest (i a : Nat) (u : Opcode) : First (aligned i a u) (163+12*i) := by
  constructor
  · rw [silence,next _ _ _ (by omega),next _ _ _ (by omega),next _ _ _ (by omega)]
    simp only [rhythm,show (163+12*i)%12=7 by omega,
      show (163+12*i+1)%12=8 by omega,show (163+12*i+2)%12=9 by omega,
      decide_eq_false (show ¬163+12*i+2<165+12*i by omega)]
    rw [show (0x669:Nat).testBit 7=false by decide,show (0x669:Nat).testBit 8=false by decide]
    simp
  intro s l h
  rw [silence,next _ _ _ (by omega),next _ _ _ (by omega),next _ _ _ (by omega),
    decide_eq_true (show s<165+12*i by omega),decide_eq_true (show s+1<165+12*i by omega),
    decide_eq_true (show s+2<165+12*i by omega),Bool.and_true,Bool.and_true,Bool.and_true] at h
  have e := live3 s
  rw [h.1,h.2.1,h.2.2] at e
  contradiction

theorem exactRead (i a : Nat) (u : Opcode) (h : First (aligned i a u) t) :
    readout (aligned i a u) t=Logic.applyMask u.val (a+i) := by
  have f := earliest i a u
  have w : t=163+12*i := by
    rcases Nat.lt_trichotomy t (163+12*i) with l|l|l
    · exact False.elim (f.2 t l h.1)
    · exact l
    exact False.elim (h.2 _ l f.1)
  rw [readout,translate,w,show 163+12*i+34=197+12*i by omega,
    show (↑(197+12*i:Nat):Int)-6-↑(atRay i-1:Nat)=site i by
      unfold atRay Saturate.cut site;omega,execute]

end Rule30.Grid.Revisit.Visit.Command
