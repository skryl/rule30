import Rule30.QueueVetoWireSource

/-! All inputs of a given width use the same clock, taps,
table and age origin. Their starting points on that clock
differ. Later launches are reached by genuine Binary moves. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)

def clock (n : Nat) : Clock where
  x := Rewrite.anchor
  d := -1
  P := 2
  E := 2^(2*n)
  B j := Copper.locate Rewrite.anchor (-1) (-3) (2*2^j)
  H := fun i l => Rewrite.fixed i (by omega)
  L j := Copper.found (lower (-3) 9 5) (by decide) (Rewrite.changes j)

theorem loaded (n : Nat) : Queue.Binary.Loaded (clock n) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (2:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  exact Rewrite.top.higher 1 i.val

def slot (w : Word) (i : Nat) := age i (current w i).tape-(clock w.length).E
def stage (w : Word) (i : Nat) := (clock w.length).row (slot w i)
def start (w : Word) := stage w 0

variable (w : Word) (i : Nat)

private theorem shrink (s : CTS.Config program) : (CTS.next s).tape.length≤s.tape.length := by
  cases s with
  | mk p v =>
    cases v with
    | nil => exact Nat.le_refl _
    | cons b v =>
      cases b <;> simp [program,CTS.next]

theorem space : (current w i).tape.length≤Queue.Binary.capacity (clock w.length) 2 i := by
  have h : (current w i).tape.length≤(pairs w).length := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      rw [current,successor]
      exact Nat.le_trans (shrink _) ih
  rw [Queue.Binary.capacity,show (clock w.length).E=2^(2*w.length) from rfl,Nat.log2_two_pow]
  rw [pairsLength] at h
  omega

theorem priced (l : i≤2*w.length) :
    (clock w.length).E+slot w i=age i (current w i).tape ∧
    slot w 0+elapsed program (pairs w) i=slot w i := by
  let c := {clock w.length with E:=age 0 (pairs w)}
  have a := (Queue.Binary.reaches (c:=c) (p:=program) (w:=pairs w) (k:=i)
    rfl (fun j h => alive w j (by omega))).2.1
  change age 0 (pairs w)+elapsed program (pairs w) i=age i (current w i).tape at a
  have b := (Queue.Binary.bounds (pairs w)).1
  rw [pairsLength] at b
  have d : (clock w.length).E≤age 0 (pairs w) := by
    rw [show (clock w.length).E=2^(2*w.length) from rfl,age,Nat.pow_zero,Nat.one_mul]
    omega
  rw [slot,slot,show (current w 0).tape=pairs w from rfl]
  omega

theorem aligned (l : i≤2*w.length) :
    State (clock w.length) (current w i) (slot w i) ∧
    parse (clock w.length) 2 (stage w i) i (current w i).tape=true ∧
    frame (start w) (2*elapsed program (pairs w) i)=stage w i := by
  obtain ⟨a,e⟩ := priced w i l
  have b := (Queue.Flare.Focus.Path.reaches (p:=program) (w:=pairs w) (k:=i)
    (fun j h => alive w j (by omega))).1
  refine ⟨⟨i,b,a,space w i⟩,(Queue.Binary.parsed _ a (space w i) i _).mpr ⟨rfl,rfl⟩,?_⟩
  rw [start,stage,stage,←e]
  exact ((clock w.length).add _ _).symm

theorem move (l : i<2*w.length) :
    ∃ j,0<j ∧ (∀ d,Move (clock w.length) [1,1] (stage w i) d ↔ d=j) ∧
      slot w i+j=slot w (i+1) ∧ frame (stage w i) (2*j)=stage w (i+1) := by
  have a := (priced w i (by omega)).1
  have d := (priced w (i+1) l).1
  have f := (Queue.Flare.Focus.Path.reaches (p:=program) (w:=pairs w) (k:=i)
    (fun j h => alive w j (by omega))).1
  have g := alive w i l
  obtain ⟨b,u,e⟩ : ∃ b u, current w i=Queue.Flare.Focus.cfg program (3*i) (b::u) := by
    change (current w i).phase=_ at f
    change ¬CTS.halted (current w i) at g
    cases q : current w i with
    | mk v z =>
      rw [q] at f g
      cases z
      · exact False.elim (g rfl)
      exact ⟨_,_,by rw [Queue.Flare.Focus.cfg,←f]⟩
  have c := space w i
  rw [e] at a c
  change _=age i (b::u) at a
  rw [show current w (i+1)=CTS.next (current w i) from successor ..,e,Queue.Flare.Focus.step] at d
  change _=age (i+1) (u++Queue.Binary.emit program i b) at d
  rw [←(Queue.Binary.crossed ..).2,←a] at d
  have q := (Queue.Binary.rawMove (clock w.length) (loaded _) a c)
  have t : slot w i+Queue.Binary.cost program i b u=slot w (i+1) := by omega
  refine ⟨_,(Queue.Binary.crossed ..).1,q,t,?_⟩
  rw [stage,stage,←t]
  exact ((clock w.length).add _ _).symm

end Rule30.QueueVeto.Wire
