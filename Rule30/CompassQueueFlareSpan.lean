import Rule30.CompassQueueFlareBeaconBoundary

/-! An inverse-free 28-cell patch. One cell is the first input
bit. Two ordinary commands bring its newly written copy to the
marked phase. A westward return reaches a fixed detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span
open Pulse (Word)
open CTS (Program next initial)
open Fast (Clock Top)
open Focus.Path (state elapsed)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def program : Program where
  size := 3
  positive := by decide
  rules i := if i.val=0 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨2,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else ([]:Word)).length≤2
    split <;> decide

def input (b : Bool) := [b,true]
def fuel (b : Bool) := if b then 0xdb36c78 else 0xd936c78
def select (w : Word) := w.head?.getD false
def board (n : Nat) (b : Bool) := Rounds.install n (fuel b)
def code (n : Nat) := Rounds.code n (fun w => fuel (select w))

variable (n : Nat) (b : Bool)

theorem placed (w : Word) : (code n).row w=board n (select w) := Rounds.encoded ..

theorem top : Top (board n b) (site n) (fuel b) := Rounds.initial n _

theorem ready : Armed (board n b) (site n) :=
  Rounds.armed n (by cases b <;> decide)

theorem returns : ∀ i≥site n+↑(26:Nat),frame (board n b) (2^1) i=board n b i :=
  (top n b).returns (k:=26) (by cases b <;> decide)

def clock := Rounds.clock n (fuel b) 1 26 (launch 0 (input b)) (returns n b)

theorem loaded : (clock n b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (fuel b) 1).testBit (27+i.val))=Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(top n b).run 1 (27+i.val)]
  change frame (board n b) 1 (site n+↑(26:Nat)+1+↑i.val)=_
  exact congrArg (frame (board n b) 1)
    (show site n+↑(26:Nat)+1+↑i.val=site n+↑(27+i.val:Nat) by omega)

theorem firstTap : (clock n b).tap 1=site n+21 :=
  (clock n b).locate ((top n b).higher 21) 1 (by
    rw [show (clock n b).P=2 from rfl];cases b <;> decide)

theorem childTap : (clock n true).tap 7=site n+10 :=
  (clock n true).locate ((top n true).higher 10) 7 (by
    rw [show (clock n true).P=2 from rfl];decide +kernel)

theorem value : board n b ((clock n b).tap 1)=b := by
  rw [firstTap]
  have h := top n b 21
  cases b <;> exact h

theorem same (i : Int) (l : i≠site n+21) : board n false i=board n true i := by
  rw [board,board,Rounds.install,Rounds.install,
    show fuel true=fuel false ^^^ 2^21 by decide,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rfl
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem turned :
    Copy.flip ((code n).row (input false)) (site n+21)=(code n).row (input true) := by
  rw [placed,placed]
  funext i
  rw [Copy.flip]
  split
  · rename_i e
    subst i
    change (!board n false (site n+21))=board n true (site n+21)
    rw [←firstTap n false,value,firstTap,←firstTap n true,value]
    rfl
  exact same n i (by assumption)

theorem path : Couple.Path target (input b) 2 := by
  intro i l
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;>
    cases b <;> unfold CTS.halted Plan.Target.marked <;> decide

theorem source : Halts next target.marked (initial program (input b)) ↔ b=true := by
  constructor
  · rintro ⟨i,h⟩
    by_cases l : i<2
    · exact False.elim ((path b i l).2 h)
    cases b
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
      rw [Focus.Path.plus] at h
      exact False.elim (Queue.silent (p:=target) (c:=state program (input false) 2) rfl j h)
    rfl
  rintro rfl
  exact ⟨2,rfl,rfl⟩

theorem elapsed2 : elapsed program (input true) 2=393 := by decide

theorem observer : (∃ i,(clock n b).RawReport [1,0,0] 2 i 0) ↔ b=true := by
  rw [←source]
  exact ((clock n b).rawObserver (p:=target) (loaded n b) (w:=input b) rfl).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span
