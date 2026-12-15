import Rule30.CompassQueueFlareRetryRemove

/-! A bijection between the successful raw Queue trials and the
two possible detector reports, including both trials on 11. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
open Pulse (Word)
open Fast (Clock)
open Focus.Path (elapsed)
open Ruler (frame)

def date (i : Nat) := if i=0 then 221 else 2936

variable (a b : Bool)

theorem both :
    let q := clock a b
    (alarm.fires (run (start a b) 221) ↔ q.Mark 2 0 (q.row 0)) ∧
    (alarm.fires (run (start a b) 2936) ↔ q.Mark 2 0 (q.row (last a b))) := by
  exact ⟨(early a b).trans (moves a b).2.2.1.symm,
    (late a b).trans (moves a b).2.2.2.2.symm⟩

theorem reports (t : Nat) :
    alarm.fires (run (start a b) t) ↔
    ∃ i,(clock a b).RawReport [0,1] 0 i 0 ∧ t=date i := by
  rw [exact]
  constructor
  · rintro (⟨e,rfl⟩|⟨e,rfl⟩)
    · exact ⟨0,(report a b 0).mpr (.inl ⟨rfl,e⟩),rfl⟩
    exact ⟨2,(report a b 2).mpr (.inr ⟨rfl,e⟩),rfl⟩
  rintro ⟨i,h,rfl⟩
  rcases (report a b i).mp h with ⟨rfl,e⟩|⟨rfl,e⟩
  · exact .inl ⟨e,rfl⟩
  exact .inr ⟨e,rfl⟩

theorem past {i : Nat} (h : (clock a b).RawReport [0,1] 0 i 0) :
    (clock a b).P*elapsed program (input a b) i<date i := by
  rw [show (clock a b).P=2 from rfl]
  rcases (report a b i).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases b <;> decide
  cases a <;> decide

theorem distinct {i j : Nat} (f : (clock a b).RawReport [0,1] 0 i 0)
    (g : (clock a b).RawReport [0,1] 0 j 0) (e : date i=date j) : i=j := by
  have p := (report a b i).mp f
  have q := (report a b j).mp g
  unfold date at e
  split at e <;> split at e <;> omega

def Site (q : Clock) (n j : Nat) (t : Nat) (r : Int) :=
  t=q.P*n ∧ r=q.tap (j+1)+↑t ∧
  run q.x t r=Key.polarity q j ∧
  ∀ k u,q.parse (fun i => Copy.flip (run q.x t) r (i+↑t)) k (true::u)≠true

theorem located {q : Clock} {n j : Nat} {w : Word} {t : Nat} {r : Int}
    (g : q.E+n=launch j (true::w)) (h : t=q.P*n) (p : r=q.tap (j+1)+↑t) :
    Site q n j t r := by
  refine ⟨h,p,?_,?_⟩
  · rw [p,h]
    exact (Key.head g).mpr rfl
  rw [p,h,Late.editedFrame]
  exact Late.disarm g

theorem initialSite : Site (clock true b) 0 0 0 74 := by
  refine located (q:=clock true b) (n:=0) (j:=0) (w:=[b]) (t:=0) (r:=74) rfl rfl ?_
  rw [show 0+1=1 from rfl,firstTap]
  rfl

theorem writerSiteIs :
    Site (clock a true) (middle a) 3 (writer a) ↑(writerSite a) := by
  refine located (q:=clock a true) (n:=middle a) (j:=3) (w:=[]) (secondAge 0 a true) rfl ?_
  rw [show 3+1=4 from rfl,secondTap]
  cases a <;> rfl

theorem childSite : Site (clock a true) (last a true) 6 (child a) 846 := by
  refine located (q:=clock a true) (n:=last a true) (j:=6) (w:=[]) (finalAge 0 a true) rfl ?_
  rw [show 6+1=7 from rfl,childTap]
  cases a <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
