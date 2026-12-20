import Rule30.TrackSpoolSpindleReelRankLow

/-!
The second high-phase pass. Each candidate tag gets a common
P.length+2 operations. The last operation supplies just the four
trailer sites and emits no X byte. Empty operations have no live
command tag, as checked by Reel.action.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Pass (printed select retained)
open Burst (Symbol took)
set_option maxHeartbeats 4800000

def partY (a : Symbol) (o : Op) := (y a o).take 8
def stopY (a : Symbol) (o : Op) := (y a o).drop 8

def feed (P : Word) (c : Token) (keep : Bool) :=
  if c=some (some true) then
    (none,keep)::P.map (fun b => (some (some b),keep))
  else (c,keep)::List.replicate P.length (none,keep)
def code (P : Word) (k : Nat) (t : Tag) : List Op :=
  let cmd := if regular k t.rank then t.cmd else none
  feed P cmd (chosen k t.rank)++[(cmd,false)]

theorem feedLength (P : Word) (c : Token) (keep : Bool) :
    (feed P c keep).length=P.length+1 := by
  rw [feed];split <;> simp

theorem codeLength (P : Word) (k : Nat) (t : Tag) :
    (code P k t).length=P.length+2 := by
  simp [code,feedLength]

theorem blank (a : Symbol) (keep : Bool) (n : Nat) :
    (List.replicate n (none,keep)).flatMap (partY a)=[] ∧
    (List.replicate n (none,keep)).flatMap (z a)=[] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,List.flatMap_cons,ih.1,ih.2]
    cases keep <;> exact ⟨rfl,rfl⟩

theorem payload (a : Symbol) (keep : Bool) (P : Word) :
    let u := P.map (fun b => (some (some b),keep) : Bool → Op)
    u.flatMap (partY a)=(if a=some true then P.flatMap Burst.chunk else []) ∧
    u.flatMap (z a)=(if a=some true ∧ keep then Weave.input P else []) := by
  induction P with
  | nil => simp [Weave.input]
  | cons b w ih =>
    dsimp only at *
    simp only [List.map_cons,List.flatMap_cons,ih.1,ih.2]
    cases a with
    | none => cases keep <;> exact ⟨rfl,rfl⟩
    | some c => cases c <;> cases b <;> cases keep <;> exact ⟨rfl,rfl⟩

theorem feedOutput (P : Word) (c : Token) (a : Symbol) (keep : Bool) :
    let u := feed P c keep
    u.flatMap (partY a)++stopY a (c,false)=printed (Burst.capture P) (claim c a) ∧
    u.flatMap (z a)++z a (c,false)=printed (Burst.result P) (Burst.accept (claim c a) keep) := by
  dsimp only
  rw [feed]
  split
  · subst c
    rw [List.flatMap_cons,List.flatMap_cons,(payload a keep P).1,(payload a keep P).2]
    cases a with
    | none => cases keep <;> exact ⟨rfl,rfl⟩
    | some b =>
      cases b <;> cases keep <;> simp [partY,stopY,y,z,printed,claim,Burst.emit,Burst.accept,
        Burst.capture,Burst.result,Track.emit]
      all_goals rfl
  rename_i l
  rw [List.flatMap_cons,List.flatMap_cons,(blank a keep P.length).1,(blank a keep P.length).2]
  have g : claim c a≠some true := by
    obtain ⟨i,rfl⟩ := Reel.chosen c
    obtain ⟨j,rfl⟩ := Burst.picked a
    exact (by decide : ∀i j,choice i≠some (some true) →
      claim (choice i) (Burst.pick j)≠some true) i j l
  unfold partY stopY y z
  generalize claim c a=d at *
  cases d with
  | none => cases keep <;> exact ⟨rfl,rfl⟩
  | some v =>
    cases v
    · cases keep <;> exact ⟨rfl,rfl⟩
    contradiction

theorem codeOutput (P : Word) (k : Nat) (t : Tag) (a : Symbol) :
    let c := if regular k t.rank then t.cmd else none
    let w := feed P c (chosen k t.rank)
    w.flatMap (partY a)++stopY a (c,false)=showTag (regular k) (Burst.capture P) a t ∧
    w.flatMap (z a)++z a (c,false)=showTag (chosen k) (Burst.result P) a t := by
  dsimp only
  have h := feedOutput P (if regular k t.rank then t.cmd else none) a (chosen k t.rank)
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · cases e : regular k t.rank <;> simp [showTag,e,claim,printed]
  cases e : chosen k t.rank
  · simp [Burst.accept,showTag,e,printed]
  have g : regular k t.rank=true := decide_eq_true (present e)
  simp [Burst.accept,showTag,e,g]

end Rule30.TrackSpool.Spindle.Reel.Rank
