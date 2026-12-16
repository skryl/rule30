import Rule30.WatchHeadCanalMeterThirteenTwoStep

/-! Test generated entries independently. On the genuine trajectory
the selected values are already present, so no bit changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
open Packet

def afterFirst (x : Row) (p : Data) := setFirst (Rule30.step x) p
def afterWrites (x : Row) (p q : Data) := setWrites (Rule30.step (afterFirst x p)) q
def path (x : Row) (p q : Data) : Nat → Row
  | 0 => x
  | 1 => afterFirst x p
  | k+2 => run (afterWrites x p q) k

variable {x : Row} {p : Data}

theorem At.setFirst (a : At x 1 p) (q : Data) : At (Two.setFirst x q) 1 q := by
  obtain ⟨h,z,m,r⟩ := a
  obtain ⟨_,j,u⟩ := firstCheck p q z m
  refine ⟨?_,_,j,?_⟩
  · intro i
    rw [Two.setFirst,trial,if_neg (by omega),trial,if_neg (by omega),h]
  intro i l
  simp only [Two.setFirst,trial,show (1:Int)+↑i=9 ↔ i=8 by omega,
    show (1:Int)+↑i=7 ↔ i=6 by omega,←r i l]
  exact u ⟨_,l⟩

theorem At.setWrites (a : At x 2 p) (q : Data) : At (Two.setWrites x q) 2 q := by
  obtain ⟨h,z,m,r⟩ := a
  obtain ⟨_,j,u⟩ := writesCheck p q z m
  refine ⟨?_,_,j,?_⟩
  · intro i
    rw [Two.setWrites,trial,if_neg (by omega),trial,if_neg (by omega),h]
  intro i l
  simp only [Two.setWrites,trial,show (1:Int)+↑i=10 ↔ i=9 by omega,
    show (1:Int)+↑i=6 ↔ i=5 by omega,←r i l]
  exact u ⟨_,l⟩

theorem At.sameFirst (a : At x 1 p) : Two.setFirst x p=x := by
  rw [←a.first,Two.first,Two.setFirst,Bool.not_not,identity,identity]

theorem At.sameWrites (a : At x 2 p) : Two.setWrites x p=x := by
  rw [←a.written,Two.written,Two.setWrites,Bool.not_not,identity,identity]

theorem Start.one (a : Start x p) : At (Rule30.step x) 1 p :=
  (a.begin.advance (by have := length p;omega)).2

theorem Start.first (a : Start x p) (q : Data) : At (afterFirst x q) 1 q :=
  a.one.setFirst q

theorem Start.two (a : Start x p) (q : Data) :
    At (Rule30.step (afterFirst x q)) 2 q :=
  ((a.first q).advance (by have := length q;omega)).2

theorem Start.rewrite (a : Start x p) (q r : Data) :
    At (afterWrites x q r) 2 r := (a.two q).setWrites r

theorem Start.genuine (a : Start x p) : path x p p=run x := by
  have s : afterFirst x p=Rule30.step x := a.one.sameFirst
  have h : afterWrites x p p=run x 2 := by
    rw [afterWrites,(a.two p).sameWrites,s]
    rfl
  funext i
  match i with
  | 0 => rfl
  | 1 => exact s
  | k+2 => rw [path,h,←run_add,Nat.add_comm]

theorem Start.pins (a : Start x p) (q : Data) :
    input x=p ∧ Two.first (Rule30.step x)=p ∧ written (Rule30.step (afterFirst x q))=q :=
  ⟨a.received,a.one.first,(a.two q).written⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
