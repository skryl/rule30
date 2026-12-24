import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTimer
import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainWire

/-! No western preparation is required for the 21 cells. Every
return, sample and decision is an ordinary physical Rule 30 event. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer

def installed (x : Row) (i : Int) (u : State) := channel x (i-1) u.word

def ray (x : Row) (i : Int) (t j : Nat) := Rule30.run x t (i-1+↑t+↑j)

variable {x : Row} {i : Int} {u : State}

theorem physical (h : installed x i u) (t j : Nat) : ray x i t j=bit u t j := by
  have g : Packet.Has x (i-1) (j+1+2*t) (Rearm.value u.word) :=
    fun k _ => (Rearm.exactValue u.word k).trans (h k).symm
  rw [bit,bits,Rearm.flight_eq]
  exact (g.after (m:=j+1) t (Nat.le_refl _) j (by omega)).symm

theorem reload (h : installed x i u) :
    installed (Rule30.run x 256) (i+256) u.next := by
  intro j
  have g := physical h 256 j
  rw [bit,rewrites,Rearm.exactValue,ray,show i-1+↑(256:Nat)+↑j=i+256-1+↑j by omega] at g
  exact g

theorem repeated (h : installed x i u) (m : Nat) :
    installed (Rule30.run x (256*m)) (i+256*↑m) (u.series m) := by
  induction m with
  | zero => simpa [Rule30.run,State.series] using h
  | succ m ih =>
    rw [Nat.mul_succ,run_add,show i+256*↑(m+1:Nat)=i+256*↑m+256 by omega,State.series]
    exact reload ih

def triple (x : Row) (i : Int) (n : Nat) :=
  (Rule30.run x (n+2) (i+4),Rule30.run x (n+3) (i+4),Rule30.run x (n+4) (i+4))

private theorem atPort (h : installed x i u) (t j : Nat) (a : Int)
    (l : i-1+↑t+↑j=a) : Rule30.run x t a=bit u t j := by
  rw [←l]
  exact physical h t j

theorem compare (h : installed x i u) :
    triple x i 0=(u.zero,false,u.test) := by
  rw [triple,atPort h (0+2) 3 _ (by omega),atPort h (0+3) 2 _ (by omega),
    atPort h (0+4) 1 _ (by omega)]
  exact (reads u).1.1

theorem delayed (h : installed x i u) (r : u.zero=false) :
    triple x (i+8) 8=(true,false,!u.program) := by
  rw [triple,atPort h (8+2) 3 _ (by omega),atPort h (8+3) 2 _ (by omega),
    atPort h (8+4) 1 _ (by omega)]
  exact (reads u).1.2.1 r

theorem emit (h : installed x i u) :
    let t := u.release
    (Rule30.run x t (i+↑t),Rule30.run x t (i+↑t+1),Rule30.run x t (i+↑t+2))=
      (u.program ^^ !u.flag,u.flag,u.flag) := by
  dsimp only
  rw [atPort h u.release 1 _ (by omega),atPort h u.release 2 _ (by omega),
    atPort h u.release 3 _ (by omega)]
  exact (reads u).1.2.2.1

theorem controls (h : installed x i u) :
    Rule30.run x 9 (i+11)=u.flag ∧ Rule30.run x 17 (i+19)=u.flag ∧
      Rule30.run x 19 (i+19)=u.next.program := by
  rw [atPort h 9 3 _ (by omega),atPort h 17 3 _ (by omega),atPort h 19 1 _ (by omega)]
  exact (reads u).1.2.2.2

theorem contact (h : installed x i u) (g : u.hold=false) :
    let t := u.gate
    (Rule30.run x t (i+↑t-1),Rule30.run x t (i+↑t),Rule30.run x t (i+↑t+1),
      Rule30.run x t (i+↑t+2))=(u.target,!u.test,false,true) := by
  dsimp only
  rw [atPort h u.gate 0 _ (by omega),atPort h u.gate 1 _ (by omega),
    atPort h u.gate 2 _ (by omega),atPort h u.gate 3 _ (by omega)]
  exact (reads u).2 g

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer
