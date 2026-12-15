import Rule30.CompassQueueFlareSpanSignal

/-! All three command rows, the generated head, and the
diagnostic parse use the same clock as the original input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span
open Pulse (Word)
open Fast (Clock fetchRaw)
open Ruler (frame)
open Focus.Path (state elapsed)
open CTS (initial next)
open Prefix (alarm)

variable (n : Nat) (b : Bool)

theorem secondTap :
    (clock n b).tap 4=site n+↑(if b then 16 else 14 : Nat) ∧
    board n b ((clock n b).tap 4)=true := by
  have e := (clock n b).locate ((top n b).higher (if b then 16 else 14)) 4 (by
    rw [show (clock n b).P=2 from rfl];cases b <;> decide)
  refine ⟨e,?_⟩
  rw [e,top n b]
  cases b <;> decide

theorem exhausted :
    let q := clock n false
    q.parse (q.row 0) 0 [false,true]=true ∧
    (∀ j,q.RawMove [1,0,0] (q.row 0) j ↔ j=3) ∧
    q.parse (q.row 3) 3 [true]=true ∧
    (∀ j,q.RawMove [1,0,0] (q.row 3) j ↔ j=8) ∧
    q.parse (q.row 11) 6 []=true ∧
    (∀ j,¬q.RawMove [1,0,0] (q.row 11) j) ∧
    (state program (input false) 2).tape=[] := by
  let q := clock n false
  have a : q.E+0=launch 0 [false,true] := rfl
  have d : q.E+3=launch 3 [true] := rfl
  have z : q.E+11=launch 6 [] := rfl
  refine ⟨(q.parsed a ..).mpr ⟨rfl,rfl⟩,q.rawMove (loaded n false) a,
    (q.parsed d ..).mpr ⟨rfl,rfl⟩,q.rawMove (loaded n false) d,
    (q.parsed z ..).mpr ⟨rfl,rfl⟩,?_,rfl⟩
  rintro j ⟨k,u,w,h,_⟩
  have e := ((q.parsed z ..).mp h).2
  cases e

theorem firstRead :
    let q := clock n true
    q.parse (q.row 0) 0 [true,true]=true ∧
    fetchRaw [1,0,0] (q.table 1 (q.row 0)) 0=[true] ∧
    (∀ j,q.RawMove [1,0,0] (q.row 0) j ↔ j=385) ∧
    (state program (input true) 1).tape=[true,true] := by
  let q := clock n true
  have a : q.E+0=launch 0 [true,true] := rfl
  have f : q.table 1 (q.row 0)=[true] := q.rawRead (loaded n true) 0
  refine ⟨(q.parsed a ..).mpr ⟨rfl,rfl⟩,?_,q.rawMove (loaded n true) a,rfl⟩
  rw [f];rfl

theorem secondRead :
    let q := clock n true
    q.parse (q.row 385) 3 [true,true]=true ∧
    fetchRaw [1,0,0] (q.table 1 (q.row 385)) 3=[] ∧
    (∀ j,q.RawMove [1,0,0] (q.row 385) j ↔ j=8) ∧
    (state program (input true) 2).tape=[true] := by
  let q := clock n true
  have a : q.E+385=launch 3 [true,true] := rfl
  have f : q.table 1 (q.row 385)=[true] := q.rawRead (loaded n true) 385
  refine ⟨(q.parsed a ..).mpr ⟨rfl,rfl⟩,?_,q.rawMove (loaded n true) a,rfl⟩
  rw [f];rfl

theorem age : (clock n true).E+393=launch 6 [true] := rfl

theorem finalRead :
    let q := clock n true
    q.parse (q.row 393) 6 [true]=true ∧ q.Mark 3 2 (q.row 393) := by
  have h := ((clock n true).parsed (age n) 6 [true]).mpr ⟨rfl,rfl⟩
  exact ⟨h,6,[],rfl,h⟩

theorem physical : (clock n true).tap 7+↑(786:Nat)=pin n := by
  rw [childTap,pin];omega

theorem actual : (clock n true).row 393 ((clock n true).tap 7)=false ∧
    run (board n true) 786 (pin n)=false ∧ Key.polarity (clock n true) 6=false := by
  let q := clock n true
  have w := (top n true).run 786 10
  have d : (Watched.Control.Motion.Vault.Ray.walk (fuel true) 786).testBit 10=false := by
    decide +kernel
  rw [d,frame,show site n+↑(10:Nat)+↑(786:Nat)=pin n by unfold pin;omega] at w
  have h : q.row 393 (q.tap 7)=false := by
    rw [Clock.row,frame,show q.P*393=786 by rw [show q.P=2 from rfl],show q.tap 7+↑(786:Nat)=pin n from physical n]
    exact w
  exact ⟨h,w,((Key.head (age n)).mpr rfl).symm.trans h⟩

theorem disarmed : ¬(clock n true).Mark 3 2 (fun i => edit n (i+786)) := by
  have a := Late.editedFrame (clock n true) 393 6
  rw [show (clock n true).P*393=786 by rw [show (clock n true).P=2 from rfl],show 6+1=7 from rfl,physical] at a
  have e : (fun i => edit n (i+786))=Late.damaged (clock n true) 393 6 := a
  rw [e]
  rintro ⟨j,u,_,p⟩
  exact Late.disarm (age n) j u p

theorem control : first (run (board n true) 786) (6811+26*n) ∧
    first (edit n) (8923+26*n) := by
  refine ⟨⟨?_,?_⟩,delayed n⟩
  · rw [←run_add,show 786+(6811+26*n)=7597+26*n by omega];exact (positive n).1
  intro j l
  rw [←run_add]
  exact (positive n).2 _ (by omega)

theorem verdict : alarm.eventually (board n b) ↔ b=true := by
  rw [Prefix.hears]
  cases b
  · exact iff_of_false (negative n) (by decide)
  exact iff_of_true (positive n).rings rfl

def answer : Couple.Answer target where
  w := input b
  clock := clock n b
  loaded := loaded n b
  launched := rfl
  sound h := (observer n b).mpr ((verdict n b).mp h)
  answer h := by
    have u := (observer n b).mp h
    subst b
    refine ⟨2,7597+26*n,?_,?_,positive n⟩
    · exact ((clock n true).rawMarkedStep (p:=target) (loaded n true)
        ((clock n true).start (w:=input true) rfl) 2).mp ⟨rfl,rfl⟩
    change 2*elapsed program (input true) 2<_
    rw [elapsed2];omega

theorem starts : (Couple.Answer.simulation target).Rel
    (initial program (input b)) ((code n).row (input b)) := by
  rw [placed]
  exact (answer n b).initRel

theorem correct : Halts next target.marked (initial program (input b)) ↔
    alarm.eventually ((code n).row (input b)) :=
  (Couple.Answer.simulation target).correct (starts n b)

theorem vacant : ∀ t,¬alarm.fires (run ((code n).row []) t) := by
  rw [placed]
  exact fun t h => negative n ⟨t,(Prefix.fires _).mp h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span
