import Rule30.BobbinShuntCycle

/-! Two unmodified physical inputs. At every fourth generated sweep the same command writes X on both. Its sole high lands one place later on the second orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false
set_option maxRecDepth 12000

open Weft (Port Distinct)

def left : Pair := (false,true)
def right : Pair := (true,false)
def lapEnd (n : Nat) := 4*n+3

theorem endAt (n : Nat) : stage (lapEnd n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show lapEnd (n+1)=lapEnd n+4 by unfold lapEnd;omega]
    exact (lap [] (lapEnd n)).1.trans ih

variable (p : Port) (x y z : Word) {l r : Bank}

structure Split (t u : Nat) (l : Bank) : Prop where
  low : Distinct p.task x y z (lowPort t 0 l)
  highY : Writes p x y (highPort t 0 l) false [false]
  highZ : Writes p x z (highPort t 0 l) false [false]
  commonY : Writes p x y (highSent t 0 l left) true X
  commonZ : Writes p x z (highSent t 0 l left) true X
  routeY : Signal (loaded p x y) (highSent t 0 l left) u (work l+high 1-1)
  routeZ : Signal (loaded p x z) (highSent t 0 l left) u (work l+high 1)
  replyY : Writes p x y (u+(work l+high 1-1)) true X
  replyZ : Writes p x z (highPort u 1 l) true [false]
  result : Distinct p.task x y z (highPort u 1 l)

theorem compareRuns (e : p.accept x=false) (m : y.length=z.length) {t u : Nat}
    (a : Cycle p x y t u 0 l left (false,false)) (b : Cycle p x z t u 0 l right (false,true)) :
    Split p x y z t u l := by
  have f : hdest 0 l (false,true)=work l+high 1 := by
    change work l+high 1+0+1-1=_
    omega
  have g := b.hs
  have h := b.output
  rw [f] at g h
  exact ⟨Weft.separate _ _ _ _ e m a.lowTest.head b.lowTest.head (by decide),
    a.highTest,b.highTest,a.highProducer,b.highProducer,a.hs,g,a.output,h,
    Weft.separate _ _ _ _ e m a.highResult.head b.highResult.head (by decide)⟩

theorem splitAt (e : p.accept x=false) (m : y.length=z.length)
    (a : p.code x y=seed (l++left::r)) (b : p.code x z=seed (l++right::r)) (n : Nat) :
    let w := l++left::r
    let t := atSweep p x y w (lapEnd n)
    let u := atSweep p x y w (lapEnd n+1)
    lapEnd n≤Weft.time p.task x y t ∧ Split p x y z t u l := by
  have q := automatic p x y e a (lapEnd n)
  have s := automatic p x z e b (lapEnd n)
  have f : (l++left::r).length=(l++right::r).length := by simp
  have g (j : Nat) : atSweep p x z (l++right::r) j=atSweep p x y (l++left::r) j := by
    unfold atSweep Weft.Port.offset Weft.launch
    rw [sync f,m]
  dsimp only at q s
  rw [←Counter.state,endAt] at q
  rw [←Counter.state,endAt,g,g] at s
  exact ⟨(installed _ _ _ e a _).2.1,compareRuns _ _ _ _ e m q s⟩

def oneBit (f : Word → Bool) := device f [fun _ v =>
  let b := (v[0]?).getD false
  (b,!b)]

theorem paired (f : Word → Bool) (e : f x=false) (n : Nat) :
    let q := oneBit f
    let t := atSweep q x [false] [left] (lapEnd n)
    let u := atSweep q x [false] [left] (lapEnd n+1)
    lapEnd n≤Weft.time q.task x [false] t ∧ Split q x [false] [true] t u [] :=
  splitAt (l:=[]) (r:=[]) (oneBit f) x [false] [true] e rfl rfl rfl n


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
