import Rule30.WatchHeadCanalMeterThirteenLink

/-! The local installation and its five separate veto tests.
A test is one Boolean flip after an ordinary step. Cases 0 through
3 involve no edits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Two (Data)
open Compass.Pulse (Word)

abbrev Case := Fin 9
def data (q : Case) : Data := match q.val with
  | 0 => (false,false)
  | 1 => (true,false)
  | 2 => (false,true)
  | _ => (true,true)
def ordinary (p : Data) : Case :=
  ⟨Two.index p,by rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide⟩
def test (i : Fin 5) : Case := ⟨4+i.val,by omega⟩
def address (q : Case) : Nat × Nat := match q.val with
  | 4 => (1,7)
  | 5 => (1,9)
  | 6 => (2,6)
  | 7 => (2,10)
  | 8 => (8,6)
  | _ => (0,0)
def flip (q : Case) (d : Int) (t : Nat) (x : Row) : Row :=
  if (address q).1=t then
    let i := d+↑(address q).2
    trial x i (!(x i))
  else x
def history (q : Case) (x : Row) (d : Int) : Nat → Row
  | 0 => x
  | t+1 => flip q d (t+1) (Rule30.step (history q x d t))

def image (q : Case) (t : Nat) (z : Nat) (v : Bool) :=
  let w := Two.image t z v
  if (address q).1=t+1 then w ^^^ (1 <<< ((address q).2-1)) else w

def frame (q : Case) : Nat → List Nat
  | 0 => [base (data q)]
  | t+1 => ((frame q t).flatMap (fun z => [image q t z false,image q t z true])).eraseDups

def display (f : Fin 19 → Bool) (k : Nat) : Word :=
  match k with
  | 5 => [!f 6] ++ Cycle.slot (f 6) (f 1) ++ Cycle.slot (f 9) (f 4)
  | 6 => [!f 5,f 9] ++ Cycle.slot (!f 9) (f 0)
  | 7 => Cycle.slot (f 8) (f 4) ++ [!f 4]
  | _ => Cycle.read f k

def near (x : Row) (d : Int) := fun i => x (d+i)
def localTape (x : Row) (d : Int) (k : Nat) :=
  display (fun i => x (d+1+↑i.val)) k

theorem dataCase (p : Data) : data (ordinary p)=p := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem real (x : Row) (d : Int) (p : Data) : history (ordinary p) x d=run x := by
  have a : address (ordinary p)=(0,0) := by
    rcases p with ⟨u,v⟩;cases u <;> cases v <;> rfl
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,flip,a,if_neg (by simp),ih];rfl

theorem nearRun (x : Row) (d : Int) (t : Nat) : run (near x d) t=near (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    simp only [Rule30.step,near,show d+(i-1)=d+i-1 by omega,
      show d+(i+1)=d+i+1 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
