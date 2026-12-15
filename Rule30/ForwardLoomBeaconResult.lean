import Rule30.ForwardLoomBeaconFamilies
import Rule30.CompassBellApertureSevenSoundPortVertical

/-! The physical input triples reconstruct the source tape.
Reading the local end bits on the nonblank triples reconstructs
its entire first generated tape. Neither reconstruction is part
of the stationary alarm. The local Queue runs are independent. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Source (tape writes Valid)
open Watched.Control.Seven.Edge.Sound (alarmBit Failed)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three two verdict)

def letters (x : Row) (m : Nat) :=
  (List.ofFn fun i : Fin m => display x i.val).flatten

def delivered (x : Row) (n : Nat) : Job :=
  (Source.read x n).map fun v => answer x n v (site n+37+↑(age (some v)))

def children (x : Row) (m : Nat) :=
  (List.ofFn fun i : Fin m => delivered x i.val).filterMap id

def halts (w : Word) := Halts CTS.next CTS.halted (CTS.initial program w)
def allowed (w : Word) := tape (decode w)=w ∧ Valid (decode w)

variable {x : Row} {s : Job} {xs : List Job} {n : Nat} {w : Word}

theorem Entry.value (a : Entry x n s) : delivered x n=s := by
  rw [delivered,Source.fromEntry a]
  cases s with
  | none => rfl
  | some v => exact congrArg some a.child

theorem playback (xs : List Job) :
    letters (load xs) xs.length=tape xs ∧ children (load xs) xs.length=writes xs := by
  have p : (List.ofFn fun i : Fin xs.length => display (load xs) i.val)=xs.map triple := by
    apply List.ext_getElem
    · simp
    intro i l _
    rw [List.length_ofFn] at l
    have e := (present (xs:=xs) (Nat.le_of_lt l)).triple
    rw [schedule,List.getElem?_eq_getElem l] at e
    simpa using e
  have q : (List.ofFn fun i : Fin xs.length => delivered (load xs) i.val)=xs := by
    apply List.ext_getElem
    · simp
    intro i _ l
    have e := (present (xs:=xs) (Nat.le_of_lt l)).value
    rw [schedule,List.getElem?_eq_getElem l] at e
    simpa using e
  rw [letters,p,children,q,tape,List.flatMap_def]
  exact ⟨rfl,rfl⟩

theorem generated (xs : List Job) :
    (Source.atStep (CTS.initial program (letters (load xs) xs.length)) (3*xs.length)).tape=
      children (load xs) xs.length := by
  rw [(playback xs).1,(playback xs).2,Source.generated];rfl

theorem sound (h : Valid xs) :
    (alarmBit.eventually (load xs) ↔ halts (tape xs)) ∧
    (Failed (load xs) ↔ halts (tape xs)) := by
  obtain ⟨v,k,a⟩ := h
  obtain ⟨_,_,g,_⟩ := selects (show writes xs=v::_ from a)
  rw [halts,Source.decides a]
  cases v with
  | false => exact ⟨iff_of_false g.never.safe.1 (by decide),
      iff_of_false g.never.safe.2 (by decide)⟩
  | true => exact ⟨iff_of_true ⟨_,g.report.first.1⟩ rfl,iff_of_true g.report.failed rfl⟩

theorem intrinsic (h : allowed w) :
    (alarmBit.eventually (code.row w) ↔ halts w) ∧
    (Failed (code.row w) ↔ halts w) ∧
    ((∃t,three (code.row w) t) ↔ halts w) ∧
    ((∃t,two (code.row w) t) ↔ halts w) := by
  obtain ⟨v,k,a⟩ := h.2
  obtain ⟨_,_,g,_⟩ := selects (show writes (decode w)=v::_ from a)
  have z := sound h.2
  have r := verdict g.1.armed
  rw [load,h.1] at z r
  exact ⟨z.1,z.2,r.1.trans z.1,r.2.trans z.1⟩

theorem exampleTape (n m k : Nat) (v : Bool) : allowed (tape (family n m k v)) := by
  rw [allowed,decoded]
  exact ⟨rfl,v,k,mask n m k v⟩

end Rule30.ForwardLoom.Beacon
