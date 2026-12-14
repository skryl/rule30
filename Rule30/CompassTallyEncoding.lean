import Rule30.CompassTallyRecover

/-!
One input word and two fixed blank periods for every width, both
initial counts and the retained data. The local equations below
refer to an ordinary orbit on that one initial row.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open Pulse (Word pack parse)
open Four.Signed (digits)
open Ruler (frame)

structure Task where
  n : Nat
  a : Nat
  b : Nat
  data : Word

def input (n a b : Nat) (data : Word) :=
  pack (digits n) (pack (digits a) (pack (digits b) data))

def task (u : Word) : Task :=
  let (n,v) := parse u
  let (a,w) := parse v
  let (b,data) := parse w
  ⟨max (Watched.pack n) (Watched.pack a),Watched.pack a,Watched.pack b,data⟩

theorem digits_eq (n : Nat) : Watched.pack (digits n)=n := by
  have h : (↑(Watched.pack (digits n)):Int)=↑n := by
    simpa [Four.Signed.bits,Four.Signed.value,show ¬(n:Int)<0 by omega] using
      Four.Signed.value.bits (↑n)
  omega

theorem parsed {n a : Nat} (h : a≤n) (b : Nat) (data : Word) :
    task (input n a b data)=⟨n,a,b,data⟩ := by
  simp [task,input,Pulse.parsed,digits_eq,Nat.max_eq_left h]

namespace Task
variable (d : Task)

def start : Int := dist d.n d.data-2*↑(tick (board d.n d.data) d.a d.b)
def stop : Int := (dist d.n d.data:Int)+d.data.length+1
def installed := (board d.n d.data).mount d.a d.b
def patch := List.ofFn fun i : Fin (d.stop+1-d.start).toNat => d.installed (d.start+↑i.val)

theorem outside (j : Int) (h : j<d.start ∨ d.stop<j) : d.installed j=false :=
  (edge d.n d.a d.b d.data).2.2 j h

end Task

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start u := (task u).start
  data u := (task u).patch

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

theorem prepare {n a : Nat} (h : a≤n) (b : Nat) (data : Word) :
    code.row (input n a b data)=(board n data).mount a b := by
  rw [encoded,parsed h]
  rfl

theorem loop {n a : Nat} (h : a≤n) (b : Nat) (data : Word) (j : Nat) :
    let q := board n data
    let t := q.elapsed a b j
    let s := iterateSource q.next (a,b) j
    let x := code.row (input n a b data)
    j≤t ∧ frame x t=q.mount s.1 s.2 ∧
      decode n data.length (radius n a b data+2*t) (frame x t)=(s.1,s.2,data) ∧
      run x t (2+↑t)=flag s.1 ∧ run x t (↑t)=parity s.2 ∧
      run x (t+1) (↑(t+1:Nat))=(run x t (↑t) ^^ run x t (2+↑t)) := by
  let q := board n data
  have u := Nat.le_trans h (room n data)
  obtain ⟨e,f⟩ := q.running u b j
  rw [prepare h]
  exact ⟨(q.simulation u b j).1,e,simulation n b j data u,f⟩

end Rule30.Rotor.Front.Pair.Compass.Tally
