import Rule30.BobbinLogicReturnCyclerTwinPulseRelay

/-! A uniform bound on consecutive startup highs outside labels 1
and 3. The bound also covers runs spanning several sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def gap : Nat → Tape → Option Nat
  | n,[] => some n
  | n,d::w =>
    if d=1 ∨ d=3 then gap 0 w else
    if n<20 then gap (n+1) w else none

def safe (w : Tape) : Prop := ∃n,n≤10 ∧ gap 10 w=some n

theorem empty : safe [] := ⟨10,Nat.le_refl _,rfl⟩

theorem gapJoin (n : Nat) (v w : Tape) :
    gap n (v++w)=(gap n v).bind (fun i => gap i w) := by
  induction v generalizing n with
  | nil => rfl
  | cons d v ih =>
    rw [List.cons_append,gap,gap]
    split
    · exact ih 0
    split
    · exact ih _
    rfl

theorem smaller {i j n : Nat} {w : Tape} (e : gap j w=some n) (p : i≤j) :
    ∃m,m≤n ∧ gap i w=some m := by
  induction w generalizing i j with
  | nil =>
    rw [gap,Option.some.injEq] at e
    exact ⟨i,by omega,rfl⟩
  | cons d w ih =>
    rw [gap] at e
    by_cases a : d=1 ∨ d=3
    · rw [if_pos a] at e
      exact ⟨n,Nat.le_refl _,by rw [gap,if_pos a,e]⟩
    rw [if_neg a] at e
    split at e
    · rename_i g
      obtain ⟨m,h,z⟩ := ih e (Nat.succ_le_succ p)
      exact ⟨m,h,by rw [gap,if_neg a,if_pos (show i<20 by omega),z]⟩
    contradiction

theorem safe.join {u v : Tape} (h : safe u) (g : safe v) : safe (u++v) := by
  obtain ⟨i,a,r⟩ := h
  obtain ⟨j,b,s⟩ := g
  obtain ⟨m,l,e⟩ := smaller s a
  exact ⟨m,by omega,by rw [gapJoin,r];exact e⟩

def checkGap (v : Tape) : Bool :=
  match gap 10 v with
  | none => false
  | some n => decide (n≤10)

theorem soundGap {v : Tape} (g : checkGap v=true) : safe v := by
  unfold checkGap at g
  split at g
  · contradiction
  rename_i n e
  exact ⟨n,of_decide_eq_true g,e⟩

/-- Check each input row. The last row needs no output condition. -/
def Track : Tape → Tape → Tape → Prop
  | [],w,[] => safe w
  | p::s,w,q::t => safe w ∧ (send p w).write=q ∧ Track s (send p w).ones t
  | _,_,_ => False

def inspect : Tape → Tape → Bool
  | [],w => checkGap w
  | p::s,w =>
    let x := Exact.sendFast p w
    checkGap w && x.write==p && inspect s x.ones

theorem checked {s w : Tape} (g : inspect s w=true) : Track s w s := by
  induction s generalizing w with
  | nil => exact soundGap g
  | cons p s ih =>
    rw [inspect,Exact.sendFast.eq,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at g
    exact ⟨soundGap g.1.1,g.1.2,ih g.2⟩

theorem Track.join {p q r v w : Tape} (a : Track p v q) (b : Track q w r) :
    Track p (v++w) r := by
  induction p generalizing q r v w with
  | nil =>
    cases q <;> cases r <;> first | contradiction | exact safe.join a b
  | cons x p ih =>
    cases q with
    | nil => contradiction
    | cons y q =>
      cases r with
      | nil => contradiction
      | cons z r =>
        rw [Track,send.append,a.2.1]
        exact ⟨a.1.join b.1,b.2.1,ih a.2.2 b.2.2⟩

theorem Track.reps {p v : Tape} (a : Track p v p) (n : Nat) : Track p (rep v n) p := by
  induction n with
  | zero =>
    have s (r : Tape) : Track r [] r := by
      induction r with
      | nil => exact empty
      | cons x y ih => exact ⟨empty,rfl,ih⟩
    exact s p
  | succ n ih => exact a.join ih

theorem Track.arm {p : Tape} {f : Digit → Tape} (g : ∀d,Track p (f d) p) (w : Tape) :
    Track p (w.flatMap f) p := by
  induction w with
  | nil => exact (g 0).reps 0
  | cons d w ih => exact (g d).join ih

def firstFour (b : Bool) : Tape := [headPhase b,1,1,1]

theorem images (b : Bool) (d : Digit) :
    Track (firstFour b) (image d) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem inks (b a : Bool) : Track (firstFour b) (ink a) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem pushes (b a : Bool) : Track (firstFour b) (push a) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem limitGate (b : Bool) (x : Pair) (w : Tape) :
    Track (firstFour b) (gate x w) (firstFour b) :=
  ((Track.arm (images b) w).join
      (((inks b false).reps (x false)).join ((inks b true).reps (x true)))).join
    (((pushes b false).reps (x false)).join ((pushes b true).reps (x true)))

theorem limitTrain {n : Nat} {b : Bool} (e : armed n b) :
    Track (firstFour b) (rep token n) [1,1,1,1] := by
  have g : safe (rep token n) := by
    clear e
    induction n with
    | zero => exact empty
    | succ k ih => exact safe.join ⟨0,by decide,rfl⟩ ih
  rw [firstFour,←show 1+phase n=headPhase b from e,Track,balance]
  exact ⟨g,rfl,empty,rfl,empty,rfl,empty,rfl,empty⟩

/-- A trailing high at label 3 changes the rear phase after
launch. The true arm emits a signal before it empties.
The false arm keeps one high forever. -/
def answer (b : Bool) : State :=
  if b then ⟨0,ticks 0 21 ++ ticks 1 21 ++ [3]⟩ else ⟨4,[1]⟩

theorem finalZero (b : Bool) :
    Track (firstFour b) (output true 0) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem finalOne (b : Bool) :
    Track (firstFour b) (output true 1) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem finalShift (b : Bool) :
    Track (firstFour b) (output true 3) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem finalHold (b : Bool) :
    Track (firstFour b) (output false 1) (firstFour b) := by
  apply checked
  decide +revert +kernel

theorem limitRelease (b : Bool) :
    Track (firstFour b) (release answer) (firstFour b) := by
  have a : Track (firstFour b) (words answer) (firstFour b) := by
    have w (d : Digit) (h : Track (firstFour b) (output true d) (firstFour b)) (k : Nat) :
        Track (firstFour b) ((ticks d k).flatMap (output true)) (firstFour b) := by
      induction k with
      | zero => exact h.reps 0
      | succ k ih => exact h.join ih
    change Track _ ([1].flatMap (output false) ++
      (ticks 0 21 ++ ticks 1 21 ++ [3]).flatMap (output true)) _
    rw [List.flatMap_append,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (finalHold b).join (((w 0 (finalZero b) _).join (w 1 (finalOne b) _)).join (finalShift b))
  exact a.join (((pushes b false).reps _).join ((pushes b true).reps _))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
