import Rule30.CompassTritProgram

/-!
Use the effective Chime compiler on the chosen rank. The trit
registers are a projection of the separately decoded whole row.
No decoding step supplies a later command time or its decisions.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words state)
open Pulse (Word)
open Sweep (label target)
open Ruler (frame)

abbrev board (data : Word) : Panel := Sweep.device data
def input (n : Nat) (data : Word) := Chime.input (state n) data
def read (d k r : Nat) (y : Row) : Words × Word :=
  let z := Chime.decode k r y
  (registers d z.1.rank,z.2)
def status (d k : Nat) (y : Row) (t : Nat) :=
  Panel.status (Sweep.clocked k y) y d t

theorem preparedRow (n : Nat) (data : Word) : Chime.code.row (input n data)=(board data).row n := by
  rw [input,Chime.prepare,Gray.rankAt]

theorem loop {n : Nat} (h : valid n) (d : Nat) (data : Word) (m : Nat) :
    let x := Chime.code.row (input n data)
    let q := board data
    let t := q.elapsed n m
    let y := frame x t
    let b := label n m
    let u := registers d b
    let bits := (decide (target b=0),decide (u.y=0))
    m≤t ∧ (∀ s, Sweep.returns data.length x m s ↔ s=t) ∧ y=q.row b ∧
      read d data.length (Chime.radius n data+2*t) y=(u,data) ∧
      (∀ s, status d data.length y s=if s=q.time b then some bits else none) ∧
      frame y (q.time b)=q.row (label n (m+1)) ∧
      registers d (label n (m+1))=command d u bits := by
  let q := board data
  obtain ⟨a,_,e⟩ := q.reaches n m
  have v := (forever h m).1
  dsimp only
  rw [preparedRow,e,Sweep.succ]
  refine ⟨a,(Sweep.recognizes n data).2 m,rfl,?_,?_,q.done _,arithmetic v d⟩
  · change read d data.length (Chime.radius n data+2*(Sweep.device data).elapsed n m) _=_
    rw [←Sweep.widthAt,read,Chime.read _ _ (Nat.le_refl _)]
    simp [Gray.rankAt]
  intro s
  rw [status,Sweep.clocked,Chime.clocked,board,Sweep.device,Chime.retained]
  exact q.observed v d s

theorem install {d : Nat} {u : Words} (h : u.y<base d) (data : Word) :
    let n := initialRank d u
    let q := board data
    let x := Chime.code.row (input n data)
    read d data.length (Chime.radius n data) x=(u,data) ∧
      (∀ i≤u.y, registers d (label n i)=⟨u.x,u.y-i⟩ ∧
        q.status (frame x (q.elapsed n i)) d (q.time (label n i))=some (false,decide (i=u.y))) ∧
      registers d (label n (u.y+1))=⟨u.x+1,base d-1⟩ := by
  let n := initialRank d u
  let q := board data
  obtain ⟨v,r,_⟩ := prepared h
  dsimp only
  rw [preparedRow]
  refine ⟨?_,?_,restart h⟩
  · rw [read,board,Sweep.device,Chime.read _ _ (Nat.le_refl _)]
    simp [Gray.rankAt,r]
  intro i hi
  obtain ⟨p,a,b⟩ := countdown h hi
  refine ⟨a,?_⟩
  rw [(q.reaches n i).2.2,q.observed (forever v i).1,if_pos rfl,
    decide_eq_false (Nat.ne_of_gt p),decide_eq_decide.mpr b]

end Rule30.Rotor.Front.Pair.Compass.Trit
