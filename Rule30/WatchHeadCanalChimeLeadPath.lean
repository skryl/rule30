import Rule30.WatchHeadCanalChimeLeadSource
import Rule30.WatchHeadCanalChimeLeadClock

/-! The genuine unreset Binary command sequence. An arbitrarily
long prefix of real commands leads to the singleton, whose one
branch writes the reserved four-bit word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Flare.Focus.Path (state plus successor)
open Compass.Pulse (Word)

variable (xs : List Letter) (a : Bool)

def current := state program (input xs a)
def steps := Binary.elapsed program (input xs a)
def marked := Halts CTS.next target.marked (CTS.initial program (input xs a))
def visible (i : Nat) := Display.date (fast xs a) (steps xs a i) (current xs a i).tape

theorem singleton : current xs a (count xs)=CTS.initial program [a] :=
  (erased (valid xs) [a]).1

theorem pass (i : Nat) (h : i<count xs) :
    (current xs a i).tape=(lead xs).drop i ++ [a] ∧ ¬target.marked (current xs a i) :=
  (erased (valid xs) [a]).2 i h

theorem crop (i : Nat) (h : i≤count xs) :
    (current xs a i).tape=(lead xs).drop i ++ [a] := by
  rcases Nat.lt_or_eq_of_le h with e|rfl
  · exact (pass xs a _ e).1
  rw [singleton,count,List.drop_length];rfl

theorem clear (i : Nat) (h : i≤count xs) :
    spaced (current xs a i).tape ∧ Display.window (current xs a i).tape≠key := by
  have g := spaced_drop (input xs a) i (noPair (valid xs) a)
  rw [input,List.drop_append_of_le_length h,←crop xs a i h] at g
  exact ⟨g,avoids _ g⟩

theorem active : Flare.Focus.Path.live program (input xs a) (count xs+1) := by
  intro i l h
  change (current xs a i).tape=[] at h
  rw [crop xs a i (by omega)] at h
  simp at h

theorem report (i : Nat) :
    Binary.Report (slow xs a) shape 0 i 0 ↔ target.marked (current xs a i) :=
  (Binary.markedStep (slow xs a) (p:=target) (loaded xs a)
    (Binary.start _ (p:=program) (w:=input xs a) rfl) i).symm

theorem launch :
    (∀i<count xs,¬Binary.Report (slow xs a) shape 0 i 0) ∧
    (Binary.Report (slow xs a) shape 0 (count xs) 0 ↔ a=true) := by
  refine ⟨fun i l => mt (report xs a i).mp (pass xs a i l).2,?_⟩
  rw [report,singleton]
  exact ⟨fun h => Option.some.inj h.2,fun e => ⟨rfl,congrArg some e⟩⟩

theorem tagEvent : marked xs a ↔ a=true := by
  constructor
  · rintro ⟨i,h⟩
    by_cases e : i<count xs
    · exact False.elim ((pass xs a i e).2 h)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [plus] at h
    change target.marked (iterateSource CTS.next (current xs a (count xs)) j) at h
    rw [singleton] at h
    exact (Chime.tag a).mp ⟨j,h⟩
  exact fun h => ⟨_,(report xs a _).mp ((launch xs a).2.mpr h)⟩

theorem prefixRank (i : Nat) (l : i≤count xs) :
    steps xs a i=partialSpan (lead xs) i := by
  have u := cost ((lead xs).take i) ((lead xs).drop i ++ [a])
  rw [←List.append_assoc,List.take_append_drop,List.length_take,
    ←count,Nat.min_eq_left l,←crop xs a i l] at u
  change Binary.age i (current xs a i).tape-Binary.age 0 (lead xs ++ [a])=_
  rw [←u,Nat.add_sub_cancel_left];rfl

theorem startRank : steps xs a (count xs)=rank xs := by
  rw [prefixRank xs a _ (Nat.le_refl _),count,partialSpan,List.take_length];rfl

theorem generated :
    (current xs true (count xs+1)).tape=flag ∧ steps xs true (count xs+1)=completed xs := by
  have e : current xs true (count xs+1)=CTS.next (current xs true (count xs)) := successor ..
  rw [e,singleton]
  refine ⟨rfl,?_⟩
  have b := cost (lead xs) [true]
  change Binary.age 0 (input xs true)+rank xs=Binary.age (count xs) [true] at b
  have g : Binary.age (count xs+1) flag=Binary.age (count xs) [true]+85*2^count xs := by
    rw [Binary.age,Binary.age,Nat.pow_succ]
    change 2^count xs*2*47=2^count xs*9+85*2^count xs
    omega
  change Binary.age (count xs+1) (current xs true (count xs+1)).tape-
    Binary.age 0 (input xs true)=completed xs
  rw [e,singleton,show (CTS.next (CTS.initial program [true])).tape=flag from rfl,g,←b,completed]
  omega

theorem moving (i : Nat) (h : i≤count xs) :
    let q := slow xs a
    let n := steps xs a i
    let c := current xs a i
    Binary.State q c n ∧ Binary.parse q 4 (q.row n) i c.tape=true ∧
    ∃d,0<d ∧ (∀t,Binary.Move q shape (q.row n) t ↔ t=d) ∧
      n+d=steps xs a (i+1) ∧ Binary.State q (CTS.next c) (n+d) :=
  Binary.move (loaded xs a) (w:=input xs a) (i:=i) rfl (fun j l => active xs a j (by omega))

theorem write :
    (∀d,Binary.Move (slow xs true) shape ((slow xs true).row (rank xs)) d ↔
      d=85*2^count xs) ∧
    (∀i v,Binary.parse (slow xs true) 4 ((slow xs true).row (completed xs)) i v=true ↔
      count xs+1=i ∧ v=flag) := by
  obtain ⟨_,_,d,_,p,e,_⟩ := moving xs true (count xs) (Nat.le_refl _)
  obtain ⟨u,g⟩ := generated xs
  rw [startRank,g,completed] at e
  rw [startRank,Nat.add_left_cancel e] at p
  obtain ⟨_,r,l⟩ := Binary.reaches (c:=slow xs true) rfl (active xs true)
  change (slow xs true).E+steps xs true (count xs+1)=Binary.age _ (current xs true _).tape at r
  change (current xs true _).tape.length≤Binary.capacity (slow xs true) 4 (count xs+1) at l
  rw [g,u] at r
  rw [u] at l
  exact ⟨p,Binary.parsed _ r l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
