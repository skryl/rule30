import Rule30.CompassGrowthCounterGuardSwitch

/-!
Both calibrations use the original finite stored program data.
A binary prefix length and one mode bit choose the translation.
A concrete crop stream for the altered row follows the changed
source successor after the very same gate edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Pulse (Word)
open Clock (Crop Covers Stream Motion Top Edited after align)
open Clock.Walker (fire)

variable {k : Nat} (p : Program k) (c : State k)
  (n : Nat) (wide : Bool)

def word : Word := wide::Pulse.pack (Four.Signed.digits n) (input p c)
def offset := if wide then shift p c n else distance p c n

def select (w : Word) : Word × Nat :=
  let (j,u) := Pulse.parse w.tail
  let n := Watched.pack j
  let d := consult (Watched.pack (Pulse.parse u).1) fun k p =>
    offset p (load k (Table.parse (limit k) u)) n (w.headD false)
  (u,d)

theorem selected : select (word p c n wide)=(input p c,offset p c n wide) := by
  have y : Watched.pack (Pulse.parse (input p c)).1=(tag p c.pc).val := by
    rw [input,Table.input,Pulse.parsed,Tally.digits_eq]
    rfl
  simp only [select,word,List.headD_cons,List.tail_cons,Pulse.parsed,Tally.digits_eq,y]
  rw [used,input,Table.parsed,restored]

def encoding : Encoding :=
  {code with
    start := fun w => code.start (select w).1-↑(select w).2
    data := fun w => code.data (select w).1}

theorem encoded : encoding.row (word p c n wide)=seed p c (offset p c n wide) := by
  have h (w : Word) : encoding.row w=(translate code (select w).2).row (select w).1 := rfl
  rw [h,selected];rfl

theorem ordinary :
    encoding.row (word p c n false)=series p c n ∧
      encoding.row (word p c n true)=plain p c n := by
  rw [encoded,encoded]
  exact ⟨rfl,rfl⟩

variable (d i : Nat)

def alternate := samples p c d i (!bit (visit (input p c) i))

theorem reflects (r : Nat) : (alternate p c d i r).data=altered p c d i r := by
  let t := stamp p c i
  let u := seed p c d
  let j := site p c d i
  let v := visit (input p c) i
  have g := built p c d i (!bit v)
  have h : run u t j=bit v := (gate p c d i).1
  change (alternate p c d i r).data=edit u t j r
  rw [edit,h]
  split
  · rename_i l;exact (g.1 _ l).1
  rename_i l
  have y := (g.2 (r-t)).1
  rw [after,show stamp p c i+(r-t)=r by unfold t at *;omega] at y
  exact y

theorem observed :
    let v := visit (input p c) i
    let w := flip v
    let q := source p c i
    let t := stamp p c i
    let s := alternate p c d i
    (∀ r, (s r).data=altered p c d i r) ∧
      report v=⟨k,p,q⟩ ∧ report w=⟨k,p,q⟩ ∧
      relay v=⟨k,p,Two.step p q⟩ ∧ relay w=⟨k,p,update p q (!expected p q)⟩ ∧
      (relay w≠relay v ↔ distinct p q) ∧
      ∀ m, fire (center s (t+m)) (Clock.Walker.track (center s) (t+m))=true ↔
        (m=0 ∧ Two.stopped p q ∧ (!expected p q)=true) ∨
        ∃ j, m=Clock.date (jump w) (move w) j ∧
          Two.stopped p (source p (update p q (!expected p q)) j) := by
  let v := visit (input p c) i
  have l : Live p (source p c i) (state (Stored.start (input p c)) i) := by
    rw [started]
    exact ((installed p c).trajectory i).1
  obtain ⟨_,_,_,_,a,b,f,g,r⟩ := l.changed
  refine ⟨reflects p c d i,a,b,f,g,r,?_⟩
  intro m
  have y : (!bit v)=(!expected p (source p c i)) := congrArg (!·) (loop p c i).2.2.1
  have z := switch p c d i (!bit v) (built p c d i _) m
  rw [←y]
  exact z

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
