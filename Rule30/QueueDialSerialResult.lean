import Rule30.QueueDialSerialDamage

/-! Toggling one early contact reverses the later exact tap and the fixed detector. Two toggles restore both readings, with the original authenticated parses still lost. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 150000

open Weft (index rank tape layout row start visit place anchor launch due)
open Weft (gap enough contact cell value altered column meeting)
open Surge (cross)
open Flare.Cut (PulseAt)
open Flare.Mill (slide slideRun slideWord)


variable (u : Pairs) (f : Nat → Bool) (j i : Nat)

theorem retained (l : j<i) :
    path u f i (whenAt u j) (whereAt u j)=answer u f (j+1) := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases e : k=j
    · subst k
      rw [(edit u f j).2,answer,answer,parity,Bool.xor_assoc]
    rw [before _ _ _ _ (by unfold whenAt date;omega)]
    exact ih (by omega)

def signal (u : Pairs) (f : Nat → Bool) (i : Nat) :=
  path u f i (Weft.meeting u) (Weft.cell u (Weft.gap u))

theorem coupled (l : i≤5*u.length+1) :
    signal u f i=answer u f i ∧
    (signal u f i=true → Hit (observation u f i) (Weft.due u)) ∧
    (signal u f i=false → Quiet (observation u f i)) := by
  obtain ⟨a,b⟩ := size u i l
  have g : signal u f i=answer u f i := transmitted u f i _ a
  rw [g]
  exact ⟨rfl,report u f i b,low u f i b⟩

theorem detects (l : i≤5*u.length+1) :
    (∃t,double (observation u f i) t) ↔ answer u f i=true := by
  obtain ⟨_,b⟩ := size u i l
  constructor
  · rintro ⟨t,h⟩
    cases g : answer u f i
    · exact False.elim ((low u f i b g).absent _ h)
    rfl
  exact fun h => ⟨_,(report u f i b h).first.1⟩

theorem one (l : j<5*u.length+1) :
    let g := fun k : Nat => decide (k=j)
    signal u g (j+1)=(!sameBits u) ∧
    ((∃t,double (observation u g (j+1)) t) ↔ ¬Lace.Mark.Stops u) := by
  intro g
  have e : parity g j=false := by
    suffices ∀k≤j,parity g k=false from this _ (Nat.le_refl _)
    intro k h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [parity,ih (by omega),show g k=false from decide_eq_false (by omega)]
      rfl
  rw [(coupled u g (j+1) l).1,detects u g (j+1) l,←Weft.equivalent,answer,
    parity,e,show g j=true from decide_eq_true rfl]
  cases sameBits u <;> decide

theorem restored (l : i+2≤5*u.length+1) :
    let g := fun k : Nat => decide (i≤k)
    signal u g (i+2)=sameBits u ∧
    ((∃t,double (observation u g (i+2)) t) ↔ Lace.Mark.Stops u) ∧
    ∀n,Weft.rank u≤n → live bob (Lace.Mark.input u) n → whenAt u i≤Weft.visit u n → ∀s v,
      ¬parse (Weft.layout u).runner s (view u g (i+2) n) n v=true := by
  intro g
  have p : ∀k<i,g k=false := fun _ h => decide_eq_false (by omega)
  have a : g i=true := decide_eq_true (Nat.le_refl _)
  have e : parity g i=false := by
    suffices ∀k≤i,parity g k=false from this _ (Nat.le_refl _)
    intro k h
    induction k with
    | zero => rfl
    | succ k ih => rw [parity,ih (by omega),p k (by omega)];rfl
  refine ⟨?_,?_,rejected u g i (i+2) (by omega) p a l⟩
  · rw [(coupled u g (i+2) l).1,answer,parity,parity,e,a,
      show g (i+1)=true from decide_eq_true (by omega)]
    simp
  rw [detects u g (i+2) l,←Weft.equivalent,answer,parity,parity,e,a,
    show g (i+1)=true from decide_eq_true (by omega)]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
