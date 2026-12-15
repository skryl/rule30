import Rule30.CompassGrowthCounterBeacon

/-!
A single binary input encoder for arbitrary tables and registers.
Only the schedule parameter and the initial machine record enter
the encoder. Four occupied sites suffice for the complete patch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon
open Pulse (Word)
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k) (c : State k) (t : Nat)

def row := Table.Beacon.row (program p) (save p c) t
def offset := Table.Beacon.origin (save p c) t
def first := t+1+2*amount p c
def input : Word := Pulse.pack (Four.Signed.digits t) (Stored.input p c)

def mount (w : Word) : Window × Nat :=
  let (d,a) := Pulse.parse w
  let t := Watched.pack d
  consult (Watched.pack (Pulse.parse a).1) fun k p =>
    let c := load k (Table.parse (limit k) a)
    (row p c t,offset p c t)

theorem mounted : mount (input p c t)=(row p c t,offset p c t) := by
  have y : Watched.pack (Pulse.parse (Stored.input p c)).1=(tag p c.pc).val := by
    rw [Stored.input,Table.input,Pulse.parsed,Tally.digits_eq]
    rfl
  simp only [mount,input,Pulse.parsed,Tally.digits_eq,y]
  rw [used,Stored.input,Table.parsed,restored]

def code := Timer.encode mount

theorem live : Live p c (row p c t) :=
  ⟨_,Table.Beacon.fits (program p) (save p c) t⟩

theorem support : Ready (row p c t).data (-↑(row p c t).bound) :=
  Table.Beacon.ready (program p) (save p c) t

theorem top : Clock.Top (row p c t).data :=
  Table.Beacon.top (program p) (save p c) t

theorem prepare : code.row (input p c t)=Clock.shift (row p c t).data (offset p c t) := by
  let w := input p c t
  have g : Ready (mount w).1.data (-↑(mount w).1.bound) := by
    unfold w
    rw [mounted]
    exact support p c t
  rw [code,Timer.assembled mount _ g,mounted]

theorem active : amount (program p) (save p c)=amount p c := by
  unfold amount
  rw [fetched]
  cases p c.pc <;> rfl

theorem horizon : Table.Beacon.first (program p) (save p c) t=first p c t := by
  rw [Table.Beacon.first,active]
  rfl

theorem room : offset p c t+first p c t<(row p c t).bound := by
  rw [←horizon]
  exact Table.Beacon.room (program p) (save p c) t

theorem shape (i : Int) :
    let u := row p c t
    let h := first p c t
    let d := offset p c t
    code.row (input p c t) i=true ↔
      i=↑d-(u.bound:Int) ∨ i=↑h ∨ i=↑h+1 ∨ i=↑d := by
  have e := (Table.Beacon.location (program p) (save p c) t).2.1
  rw [horizon] at e
  rw [prepare]
  simp only [Clock.shift,offset,row,Table.Beacon.row,decide_eq_true_eq]
  omega

theorem tip :
    first p c t+1<offset p c t := by
  have a := (Table.Beacon.location (program p) (save p c) t).2
  rw [horizon] at a
  unfold offset
  omega

theorem raw :
    let x := code.row (input p c t)
    let h := first p c t
    x h=true ∧ ∀ i, -(h:Int)≤i → i<(h:Int) → x i=false := by
  have e := room p c t
  have f := tip p c t
  refine ⟨(shape p c t _).mpr (Or.inr (Or.inl rfl)),?_⟩
  intro i l g
  rw [Bool.eq_false_iff]
  intro q
  have d := (shape p c t _).mp q
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon
