import Rule30.TrackSpoolSpindleReelRankHigh

/-! Reading one complete second-command high tag in ordinary Rule 30. -/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Burst (Symbol)
set_option maxHeartbeats 3600000

def cropped (x : Row) (j : Int) := (spotY x j).take 8
def sectionY (x : Row) (j : Int) (n : Nat) :=
  Burst.stream cropped x j n++(spotY (frame x (Reel.date n)) (line j n)).drop 8
def sectionZ (x : Row) (j : Int) (n : Nat) :=
  zs x j n++Burst.spotZ (frame x (Reel.date n)) (line j n)

variable {P : Word} {k : Nat} {t : Tag} {u v : List Op} {x : Row} {j : Int} {a : Symbol}

theorem croppedRun (h : Loaded x j a (u++v)) :
    Burst.stream cropped x j u.length=u.flatMap (partY a) := by
  induction u generalizing x j with
  | nil => rfl
  | cons o w ih =>
    rw [List.cons_append] at h
    obtain ⟨l,_,r⟩ := h.step
    rw [List.length_cons,Burst.stream,cropped,l,ih r,List.flatMap_cons]
    rfl

theorem oneSection (h : Loaded x j a (code P k t++v)) :
    sectionY x j (P.length+1)=showTag (regular k) (Burst.capture P) a t ∧
    sectionZ x j (P.length+1)=showTag (chosen k) (Burst.result P) a t ∧
    Loaded (frame x (Reel.date (P.length+2))) (line j (P.length+2)) a v := by
  have q := h.run.2.2
  rw [codeLength] at q
  rw [code,List.append_assoc,List.singleton_append] at h
  have c := croppedRun h
  have p := h.run
  rw [feedLength] at c p
  have r := p.2.2.step
  rw [sectionY,sectionZ,c,p.2.1,r.1,r.2.1]
  have g := codeOutput P k t a
  exact ⟨g.1,g.2,q⟩

def intervals (P : Word) (k : Nat) (ts : List Tag) := ts.flatMap (code P k)

def read (f : Row → Int → Nat → Word) (n : Nat) (x : Row) (j : Int) : Nat → Word
  | 0 => []
  | l+1 => f x j (n+1)++read f n (frame x (Reel.date (n+2))) (line j (n+2)) l

theorem intervals_length (P : Word) (k : Nat) (ts : List Tag) :
    (intervals P k ts).length=ts.length*(P.length+2) := by
  induction ts with
  | nil => simp [intervals]
  | cons t ts ih =>
    rw [intervals,List.flatMap_cons,List.length_append,codeLength,←intervals,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem sections {ts : List Tag} (h : Loaded x j a (intervals P k ts)) :
    read sectionY P.length x j ts.length=ts.flatMap (showTag (regular k) (Burst.capture P) a) ∧
    read sectionZ P.length x j ts.length=ts.flatMap (showTag (chosen k) (Burst.result P) a) := by
  induction ts generalizing x j with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [intervals,List.flatMap_cons] at h
    obtain ⟨l,p,e⟩ := oneSection h
    obtain ⟨u,v⟩ := ih e
    rw [List.length_cons,read,read,l,p,u,v]
    exact ⟨rfl,rfl⟩

end Rule30.TrackSpool.Spindle.Reel.Rank
