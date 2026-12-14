import Rule30.WatchHeadRomDrive

/-!
The two cells beside every output are zero exactly for a hold.
This observation is available at the launch itself, before any
timed interpretation. A separate theorem reads the decision as
the physical action of Rule 30 one tick later.
-/
namespace Rule30.HeadRom
open Ruler (frame)
open Packet (evolve)

def read (x : Row) (i : Nat) := !(x (mark i+1) || x (mark i+2))
def held (x : Row) (i : Nat) := x (mark i)==frame x 1 (mark i)

theorem action (x : Row) (i : Nat) :
    frame x 1 (mark i)=if read x i then x (mark i) else !x (mark i) := by
  rw [show 1=0+1 by decide,HeadPilot.tick,Ruler.origin,localRule,read]
  cases x (mark i) <;> cases (x (mark i+1) || x (mark i+2)) <;> rfl

theorem measure (x : Row) (i : Nat) : held x i=read x i := by
  rw [held,action]
  cases read x i <;> cases x (mark i) <;> rfl

def result (c : Fin 16) (s : Nat) :=
  let y := evolve (code c.val) ((32*s+1)%15)
  !(y.testBit 233 || y.testBit 234)

theorem reading (d : Deck) (s i : Nat) (a : i<d.length) :
    read (live d s) i=result (d.get i) (s%15) := by
  let t := 32*s+1
  have g (j : Nat) (u : j<372) :
      frame (seed d) t (lane i+↑j)=(evolve (tile d i) (t%15)).testBit j := by
    rw [reduce (by decide) (bank d) t _ (by unfold lane;omega)]
    exact (Quad.Glider.after (card d i a) (t%15) (m:=372) (by omega) j u).symm
  rw [read,live,mark,show lane i+232+1=lane i+↑(233:Nat) by omega,
    show lane i+232+2=lane i+↑(234:Nat) by omega,g _ (by decide),g _ (by decide),
    result,show (32*(s%15)+1)%15=t%15 by unfold t;omega]
  rfl

theorem inactive (c : Fin 16) :
    result c 0=false ∧ result c 5=false ∧ result c 10=false := by
  decide +revert +kernel

theorem selected (c : Fin 16) (i : Fin 4) :
    result c ((2^(5*i.val))*8%15)=c.val.testBit i.val := by
  decide +revert +kernel

theorem distinct (α β : Fin 16) (h : ∀ i : Fin 4,result α ((2^(5*i.val))*8%15)=result β ((2^(5*i.val))*8%15)) :
    α=β := by
  have e : ∀ a b : Fin 16,(∀ i : Fin 4,a.val.testBit i.val=b.val.testBit i.val) → a=b :=
    by decide +kernel
  exact e _ _ (by intro i;rw [←selected,←selected,h])

end Rule30.HeadRom
