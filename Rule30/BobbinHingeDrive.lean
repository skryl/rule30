import Rule30.BobbinHingeWrite

/-! Every ordinary generated register operand is a phase-two command. At the scheduled exit the regenerated high operand becomes the matched phase-three command. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear
open Fifo.Gear.Counter (value low high)
open Fifo.Gear.Counter.Exit (rounds)
variable (q : Job) (f : Word → Bool) (x : Word)

def tickAt (m : Nat) := offset q f x.length+Counter.Coda.date q.laps q.program (m+1)
def lowAt (m : Nat) := tickAt q f x m+low (Ring.stage m)
def highAt (m : Nat) := tickAt q f x m+high (Ring.stage m)

theorem growing (m : Nat) : tickAt q f x m+12765≤tickAt q f x (m+1) := by
  unfold tickAt
  have e : Counter.Exit.gap (m+1)=false := by simp [Counter.Exit.gap]
  have h : Counter.Coda.date q.laps q.program (m+1+1)=Counter.Coda.date q.laps q.program (m+1)+
      (12765+(Fifo.children (Counter.Coda.stock q.laps q.program (m+1))).length) := by
    rw [Counter.Coda.date,e]
    rfl
  rw [h]
  omega

theorem increasing {m n : Nat} (e : m≤n) : tickAt q f x m≤tickAt q f x n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n h ih =>
    have g := growing q f x n
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) g)

theorem schedule (m : Nat) (h : m+1<rounds q.laps) :
    m<lowAt q f x m ∧ lowAt q f x m<highAt q f x m ∧
    highAt q f x m<tickAt q f x (m+1) ∧
    tickAt q f x (m+1)≤control q f x.length := by
  have a := growing q f x m
  have b := Counter.dates (Ring.stage m)
  have g : m≤tickAt q f x m := by
    clear h a b
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have := growing q f x m;omega
  have y := increasing q f x (show m+1≤rounds q.laps-1 by omega)
  have r : tickAt q f x (rounds q.laps-1)+8377=control q f x.length := by
    rw [tickAt,Nat.sub_add_cancel (by omega),Nat.add_assoc]
    rfl
  unfold lowAt highAt
  omega

theorem operating (m : Nat) (h : m+1<rounds q.laps) :
    let p := task q f
    let d := value (f x,true) m
    Command p x (lowAt q f x m) 2 d.2 X ∧ Command p x (highAt q f x m) 2 d.1 X := by
  have b := Counter.Coda.count q.laps q.program (f x) m h
  have a := readyAt q m
  obtain ⟨_,u,v,w⟩ := schedule q f x m h
  have k : highAt q f x m≤control q f x.length := by omega
  have e (i : Nat) (z : tickAt q f x m+i≤control q f x.length) (d : Bool)
      (s : Fifo.Gear.field (base q (f x)) (Counter.Coda.date q.laps q.program (m+1)+i)=some d)
      (r : phase (Counter.Coda.date q.laps q.program (m+1)+i)=2) :
      Command (task q f) x (tickAt q f x m+i) 2 d X := by
    refine command _ _ (before _ _ (Nat.succ_le_succ z)) ?_ ?_ rfl
    · rw [tickAt,Nat.add_assoc,aligned,r]
    change (line source (seed q f x) _).head?=some d
    rw [tickAt,Nat.add_assoc,tracks q f x (Nat.le_trans a (Nat.le_add_right _ _))]
    exact s
  exact ⟨e _ (Nat.le_trans (Nat.le_of_lt u) k) _ b.1 b.2.2.1,
    e _ k _ b.2.1 b.2.2.2⟩

theorem decision : Command (task q f) x (control q f x.length) 3 (f x) [false] := by
  refine command _ _ (before _ _ (Nat.le_refl _)) ?_ ((task q f).front x) rfl
  rw [control,aligned]
  exact (selected q (f x)).2


end Rule30.ForwardLoom.Bobbin.Hinge
