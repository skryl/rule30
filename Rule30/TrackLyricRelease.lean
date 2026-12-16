import Rule30.TrackLyricGrid
import Rule30.PentaTollEastStrikeGridLatch

/-! A single successful transmission suffices. Check the incoming
stream only up to the first qualifying high. The physical western
latch then reports in every slot, with no later input conditions. -/
namespace Rule30.TrackLyric.Release
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Toll.East
open StrikeGrid.Latch (granted)
open Sender (patch offer delivered accepted after input Frequent East)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (program)
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 1500

def mount (e : Encoding) (aux : Word → Word) : Encoding :=
  {e with start := fun u => e.start (patch u (aux u)),data := fun u => e.data (patch u (aux u))}

theorem mountRow (e : Encoding) (aux : Word → Word) (u : Word) :
    (mount e aux).row u=e.row (patch u (aux u)) := rfl

def install := mount StrikeGrid.Latch.install

theorem literal (aux : Word → Word) (u : Word) :
    East ((install aux).row u) u (aux u) := by
  rw [install,mountRow]
  exact StrikeGrid.Latch.east (patch u (aux u))

theorem reaches {P : CTS.Program} {x : Row} {u y : Word}
    (h : East x u y) (q : TrackDuet.Ongoing P u) (k d : Nat) :
    let t := Sender.sampleAt (Sender.observedAge P x u.length y.length k)
    let j := Sender.origin u.length y.length+t
    t+(j-220).natAbs≤524288*(offer P x u.length y.length k+14*d)+69193 := by
  have z := Sender.reach h q k d
  dsimp only at z ⊢
  omega

def requested (P : CTS.Program) (x : Row) (n m : Nat)
    (keep : Nat → Bool) (delay : Nat → Nat) (i : Nat) :=
  i%14=5 ∧ ∃k,keep k=true ∧ i=delivered P x n m delay k

def Before (f : Nat → Prop) (j : Nat) := ∀i,i<j → ¬f i

def Onset (P : CTS.Program) (x : Row) (n m : Nat) (keep : Nat → Bool)
    (delay : Nat → Nat) (f : Nat → Prop) :=
  ∀j,Before f j → (f j ↔ requested P x n m keep delay j)

def Shows (x : Row) (f : Nat → Prop) :=
  ∀t,Penta.Toll.East.StrikeGrid.single x t ↔ ∃i,t=524288*i+70515 ∧ ∃j,j≤i ∧ f j

theorem signal (aux : Word → Word) (u : Word) :
    Shows ((install aux).row u) (granted ((install aux).row u)) := by
  rw [install,mountRow]
  exact StrikeGrid.Latch.permanent (patch u (aux u))

def Once (P : CTS.Program) (x : Row) (n m : Nat) (keep : Nat → Bool) (delay : Nat → Nat) :=
  Onset P x n m keep delay (granted x)

theorem earliest {f : Nat → Prop} {k : Nat} (a : f k) :
    ∃j,j≤k ∧ f j ∧ Before f j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃i,i<k ∧ f i
    · obtain ⟨i,l,p⟩ := e
      obtain ⟨j,d,q,r⟩ := ih i l p
      exact ⟨j,by omega,q,r⟩
    exact ⟨k,Nat.le_refl _,a,fun i l p => e ⟨i,l,p⟩⟩

theorem earlier {f g : Nat → Prop} (h : ∀j,Before f j → (f j ↔ g j)) (i : Nat) :
    (∃j,j≤i ∧ f j) ↔ ∃j,j≤i ∧ g j := by
  constructor
  · rintro ⟨k,l,z⟩
    obtain ⟨j,r,y,b⟩ := earliest z
    exact ⟨j,by omega,(h j b).mp y⟩
  rintro ⟨k,l,z⟩
  apply Classical.byContradiction
  intro e
  exact e ⟨k,l,(h k (fun j _ y => e ⟨j,by omega,y⟩)).mpr z⟩

variable {P : CTS.Program} {u y : Word} {x : Row} {signal : Nat → Prop}
  {keep : Nat → Bool} {delay : Nat → Nat}
  (east : East x u y) (display : Shows x signal)
  (q : TrackDuet.Ongoing P u)
  (w : Onset P x u.length y.length keep delay signal)

include east display q w in
theorem reports (t : Nat) :
    Penta.Toll.East.StrikeGrid.single x t ↔ ∃i,t=524288*i+70515 ∧
      ∃k,keep k=true ∧ (line P u k).length≤10 ∧ delivered P x u.length y.length delay k≤i := by
  refine (display t).trans ?_
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  refine (earlier w i).trans ?_
  constructor
  · rintro ⟨j,l,e,k,b,rfl⟩
    exact ⟨k,b,(accepted east q k (delay k)).mp e,l⟩
  rintro ⟨k,b,e,l⟩
  exact ⟨_,l,(accepted east q k (delay k)).mpr e,k,b,rfl⟩

include east display q w in
theorem fires (t : Nat) :
    Sender.after x t ↔ ∃k,keep k=true ∧ (line P u k).length≤10 := by
  constructor
  · rintro ⟨s,_,a⟩
    obtain ⟨_,_,k,e,y,_⟩ := (reports east display q w s).mp a
    exact ⟨k,e,y⟩
  rintro ⟨k,e,pos⟩
  let j := delivered P x u.length y.length delay k
  exact ⟨524288*(j+t)+70515,by omega,(reports east display q w _).mpr
    ⟨j+t,rfl,k,e,pos,Nat.le_add_right _ _⟩⟩

theorem interpreter (p : Two.CM.Table) (s : Two.CM.State)
    (a : East x (Sender.input p s) y) (d : Shows x signal)
    (h : Onset program x (Sender.input p s).length y.length keep delay signal)
    (f : Frequent keep) (t : Nat) :
    Sender.after x t ↔ Two.CM.Terminates p s := by
  have g := Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have v : TrackDuet.Ongoing program (Sender.input p s) := g.ongoing
  refine (fires a d v h t).trans (Iff.trans ?_ ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))
  constructor
  · rintro ⟨k,_,l⟩
    exact Classical.byContradiction (fun n => Nat.not_lt.mpr l (TrackAria.silence g n k))
  intro y
  obtain ⟨k,z⟩ := TrackAria.repeating g y
  obtain ⟨j,c⟩ := f k
  exact ⟨_,c,Nat.le_trans (Nat.le_of_eq (z j)) (by decide)⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Once program ((install aux).row (Sender.input p s))
      (Sender.input p s).length (aux (Sender.input p s)).length keep delay)
    (f : Frequent keep) (t : Nat) :
    Sender.after ((install aux).row (Sender.input p s)) t ↔ Two.CM.Terminates p s :=
  interpreter p s (literal aux _) (signal aux _) h f t

end Rule30.TrackLyric.Release
