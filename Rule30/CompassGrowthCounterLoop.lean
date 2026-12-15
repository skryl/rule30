import Rule30.CompassGrowthCounterDecode
import Rule30.CompassGrowthCounterLabel
import Rule30.CompassGrowthCounterWalk

/-!
One finite patch, one two-register program, arbitrary start
configuration and arbitrary instruction count. There is a direct
snapshot readout and a live observer retaining only its tap index.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame add)
open Two (Config)

def view (z : Row) (n : Nat) := PhaseReader.atSite z n

theorem unmount (n : Nat) (p : Slot) :
    view (mount n p) n=(layout n).row p := by
  funext i
  rw [view,mount,PhaseReader.atSite,PhaseReader.atSite,show -(n:Int)+(n+i)=i by omega]

theorem loop (s : Config PC) (k : Nat) :
    let n := mass s
    let q := layout n
    let p := initial s
    let v := iterateSource q.next p k
    let t := q.elapsed p k
    let z := code.row (input s)
    let c := iterateSource (Two.step program) s k
    k≤t ∧ q.Valid v ∧ frame z t=mount n v ∧ q.report v=c ∧
      0<q.cost v ∧ frame z (t+q.cost v)=mount n (q.next v) ∧
      q.report (q.next v)=Two.step program c ∧
      ∀ w, precision n v.j≤w →
        read (frame z t) w=c ∧ read (frame z (t+q.cost v)) (w+4)=Two.step program c := by
  let n := mass s
  let q := layout n
  let p := initial s
  let v := iterateSource q.next p k
  let t := q.elapsed p k
  let z := code.row (input s)
  obtain ⟨h,e,_⟩ := installed s
  obtain ⟨a,b,_,f,g⟩ := q.trajectory h k
  rw [e] at g
  have c : frame z t=mount n v := by
    rw [show z=mount n p from prepare s,moved,f];rfl
  have u : frame z (t+q.cost v)=mount n (q.next v) := by
    rw [add,c,moved,(q.step b).2];rfl
  have l : q.report (q.next v)=Two.step program (iterateSource (Two.step program) s k) :=
    (q.instruction b).trans (congrArg (Two.step program) g)
  refine ⟨a,b,c,g,(q.duration b).1,u,l,?_⟩
  intro w hw
  have i : (q.next v).j≤v.j+1 := by
    cases v with
    | move j o r =>
      rw [Track.next]
      split
      · split <;> simp [Slot.j,Track.entry]
      exact Nat.le_succ _
    | grow j => exact Nat.le_refl _
    | boot r => exact Nat.zero_le _
  have m : precision n (q.next v).j≤w+4 := by
    change precision n v.j≤w at hw
    unfold precision at *
    omega
  rw [c,u]
  exact ⟨(decoded n b hw).2.trans g,(decoded n (q.fresh b) m).2.trans l⟩

/-- No future sampling times or program states are supplied to follow. -/
theorem monitor (s : Config PC) (k : Nat) :
    let n := mass s
    let q := layout n
    let z := code.row (input s)
    let t := q.elapsed (initial s) k
    let m := iterateSource q.follow (view z n,0) k
    let c := iterateSource (Two.step program) s k
    m.1=view (frame z t) n ∧ q.read m.1 m.2=c ∧ labelFrom n m.1 m.2=c.pc ∧
      Track.jump c.pc (q.written m.1 m.2)=(Two.step program c).pc ∧
      q.delayFrom m.1 m.2=q.cost (iterateSource q.next (initial s) k) := by
  let q := layout (mass s)
  obtain ⟨a,_,i⟩ := installed s
  obtain ⟨_,b,c,e,_,_,f,_⟩ := loop s k
  have u : iterateSource q.follow (view (code.row (input s)) (mass s),0) k=
      (q.row (iterateSource q.next (initial s) k),(iterateSource q.next (initial s) k).index) := by
    rw [prepare,seed,unmount,←i];exact q.follow_all a k
  dsimp only
  rw [u,c,unmount]
  exact ⟨rfl,(q.readout b).trans e,(label_read _ b).trans (congrArg Two.Config.pc e),
    by rw [←f,q.branch b,e],(q.watch b).2.2.2.1⟩

/-- Physical DECJZ, in ordinary coordinates. The literal two-ray
flag is high exactly for a zero operand. The next instruction
label is selected by the bit Rule 30 writes. -/
theorem signal (s : Config PC) (k : Nat) :
    let n := mass s
    let q := layout n
    let p := initial s
    let t := q.elapsed p k
    let v := iterateSource q.next p k
    let z := code.row (input s)
    let c := iterateSource (Two.step program) s k
    let r := (n:Int)+q.ray v.index+↑t
    let old := run z t r
    let flag := run z t (r+2)
    let new := run z (t+1) (r+1)
    old=v.out ∧ new=(old ^^ flag) ∧ Track.jump c.pc new=(Two.step program c).pc ∧
      ((c.pc=.testX ∨ c.pc=.testY) → flag=decide ((if c.pc=.testX then c.x else c.y)=0)) := by
  let n := mass s
  let q := layout n
  let t := q.elapsed (initial s) k
  let v := iterateSource q.next (initial s) k
  let z := code.row (input s)
  let r := q.ray v.index
  obtain ⟨_,h,c,e,_,_,f,_⟩ := loop s k
  change frame z t=mount n v at c
  have g : view (frame z t) n=q.row v := by rw [c,unmount]
  have obs (a : Int) : run z t (↑n+a+↑t)=q.row v a := congrFun g a
  have later : run z (t+1) (↑n+r+↑t+1)=frame (q.row v) 1 r := by
    rw [show (↑n+r+↑t+1:Int)=↑n+r+↑(t+1:Nat) by omega]
    change frame z (t+1) (↑n+r)=_
    rw [add,c,moved,PhaseReader.atSite,show -(n:Int)+(↑n+r)=r by omega]
  dsimp only
  rw [show (↑n+r+↑t+2:Int)=↑n+(r+2)+↑t by omega]
  rw [obs,obs,later,←f,←e]
  exact ⟨(q.gate h).bit,(q.gate h).write,(q.branch h).symm,fun u => (q.zero h u).1⟩

def empty : Config PC := ⟨.testX,0,0⟩

theorem enumerates (c : Config PC) (h : c.pc=.grow → c.y=0) :
    let q := layout 0
    let z := code.row (input empty)
    let p := q.occurrence c
    ∃ k, iterateSource (Two.step program) empty k=c ∧
      frame z (q.elapsed (initial empty) k)=mount 0 p ∧
      ∀ w, precision 0 p.j≤w → read (frame z (q.elapsed (initial empty) k)) w=c := by
  let q := layout 0
  obtain ⟨b,e,k,u⟩ := q.enumerates rfl c h
  have f : iterateSource (layout (mass empty)).next (initial empty) k=q.occurrence c := u
  obtain ⟨_,_,a,g,_⟩ := loop empty k
  rw [f] at a g
  refine ⟨k,g.symm.trans e,a,?_⟩
  intro w hw
  rw [show mass empty=0 from rfl] at a
  rw [a];exact (decoded 0 b hw).2.trans e

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter
