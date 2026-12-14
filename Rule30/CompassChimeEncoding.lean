import Rule30.CompassChimeRead

/-!
One effective finite patch on fixed blank tails. The observer gets
only the length of the independent payload. In particular the empty
payload gives a single detector for all input pairs.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (Words state)
open Pulse (Word pack parse)
open Four.Signed (digits)
open Ruler (frame)

def input := Gray.input

structure Task where
  n : Nat
  data : Word

def task (w : Word) : Task :=
  let (x,t) := parse w
  let (y,data) := parse t
  ⟨(Words.mk (Watched.pack x) (Watched.pack y)).rank,data⟩

namespace Task
variable (d : Task)

def start : Int := -2*(tick d.n d.data:Int)
def stop : Int := d.data.length+1
def installed := (device d.data).row d.n
def patch := List.ofFn fun i : Fin (d.stop+1-d.start).toNat => d.installed (d.start+↑i.val)

theorem outside (j : Int) (h : j<d.start ∨ d.stop<j) : d.installed j=false :=
  (edge d.n d.data).2.2 j h

end Task

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := (task w).start
  data w := (task w).patch

theorem encoded (u : Word) : code.row u=(task u).installed := by
  let d := task u
  funext j
  rw [Encoding.row]
  change (if j<d.start then Watched.code.right.read (d.start-j-1).toNat else
    let k := (j-d.start).toNat
    if h : k<d.patch.length then d.patch.get ⟨k,h⟩
    else Watched.code.right.read (k-d.patch.length))=d.installed j
  split
  · rename_i h
    rw [d.outside _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [Task.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show d.start+↑(j-d.start).toNat=j by omega]
  rename_i h
  simp only [Task.patch,List.length_ofFn] at h
  rw [d.outside _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem prepare (u : Words) (data : Word) : code.row (input u data)=(device data).row u.rank := by
  rw [encoded]
  simp only [task,input,Gray.input,Pulse.parsed,Tally.digits_eq]
  rfl

theorem loop (u : Words) (data : Word) (m : Nat) :
    let x := code.row (input u data)
    let q := device data
    let t := q.elapsed u.rank m
    let y := frame x t
    let v := iterateSource Turn.next u m
    m≤t ∧ (∀ d, returns data.length x m d ↔ d=t) ∧ y=q.row v.rank ∧
      decode data.length (radius u.rank data+2*t) y=(v,data) ∧
      (∀ d, event data.length y d=decide (d=q.ticks v.rank)) ∧
      frame y (q.ticks v.rank)=q.row (Turn.next v).rank := by
  let q := device data
  obtain ⟨a,_,b⟩ := q.reaches u.rank m
  have v : iterateSource Turn.next u m=state (label u.rank m) := Turn.serial _ _
  dsimp only
  rw [prepare,b,v,Gray.rankAt,←width,Turn.advance,Gray.rankAt]
  exact ⟨a,(recognizes _ _).2.2 m,rfl,read _ _ (Nat.le_refl _),
    (recognizes _ _).2.1,q.transition _⟩

theorem fixed (u : Words) (m t : Nat) :
    let q := device []
    let x := code.row (input u [])
    q.returns x m t ↔ t=q.elapsed u.rank m := by
  rw [prepare]
  exact (device []).exactReturns _ _ _

end Rule30.Rotor.Front.Pair.Compass.Chime
