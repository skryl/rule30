import Rule30.CopperFlagGenerated

/-! The first 0110 anywhere on the short queue is generated three commands
into the second pass. The initial words and all earlier emissions are clean. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open State

theorem steady (q : State) (x : Word) (h : scan q x=q) (n : Nat) :
    scan q (rep x n)=q := by
  induction n with
  | zero => simp [rep,scan]
  | succ n ih => rw [rep,scanned,h,ih]

def endState (n : Nat) := if n=0 then one else two

variable (n : Nat)

theorem scanData : scan one (data n)=endState n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [data,rep,scanned,show scan one cell=two from rfl,
      steady two cell (by rfl)]
    rfl

theorem scanInput (b : Bool) : scan init (input n b)=one := by
  rw [input,stem,scanned,scanned,scanned,
    show scan init boot=one from rfl,steady one emit (by rfl),show scan one pad=one from rfl]
  cases b
  · rfl
  rw [show extension n true=jump++rep blank n from rfl,scanned,
    show scan one jump=one from rfl,steady one blank (by rfl)]

theorem scanMade : scan init (made n)=endState n := by
  rw [made,scanned,show scan init lead=one from rfl,scanData]

theorem beforeStage (b : Bool) (i : Nat) (u : i≤stage n) :
    ¬detected (current n b i) := by
  have l : stage n≤(input n b).length := by rw [lengthInput];omega
  have e : (current n b (stage n)).tape=(input n b).drop (stage n)++made n := by
    rw [written]
    have g : (input n b).drop (stage n)=extension n b := by
      rw [input,←lengthStem,List.drop_left]
    rw [g];rfl
  refine noCopy (CTS.initial program (input n b)) (stage n) l (made n) e ?_ i u
  change scan init (input n b++made n)≠bad
  rw [scanned,scanInput,made,scanned,show scan one lead=one from rfl,scanData]
  unfold endState;split <;> decide

theorem shortFirst (i : Nat) (u : i≤2) :
    ¬detected (current n false (stage n+i)) := by
  rw [current,state,plus]
  change ¬detected (iterateSource CTS.next (current n false (stage n)) i)
  rw [written,show extension n false=[] from rfl,List.nil_append]
  refine noCopy (cfg 4 (made n)) 2 (by change 2≤(made n).length;rw [lengthMade,pass];omega)
    [false] ?_ ?_ i u
  · rw [made,firstWrite];rfl
  change scan init (made n++[false])≠bad
  rw [scanned,scanMade];unfold endState;split <;> decide

theorem firstGeneration :
    detected (current n false (stage n+3)) ∧
    ∀i<stage n+3,¬detected (current n false i) := by
  constructor
  · rw [writeFlag]
    exact ⟨false::data n,[],by rw [List.append_nil];rfl⟩
  intro i l
  by_cases g : i≤stage n
  · exact beforeStage _ _ _ g
  rw [show i=stage n+(i-stage n) by omega]
  exact shortFirst n _ (by omega)

end Rule30.Copper.Flag
