import Rule30.BobbinWeftCount

/-! A carry across two unedited physical runs. The initial low bit
can vary independently of the high bit and all other registers.
At every even generated sweep, the high operand agrees. At the next
sweep, the high operands disagree on a specific physical ray. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo.Gear
open Fifo.Gear.Ring (Pair Bank stage)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

def inverse (d : Pair) : Pair := (d.1,!d.2)
def above (d : Pair) : Pair := (!d.1,d.2)

theorem twice (d : Pair) : Counter.inc (Counter.inc d)=above d := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem alternating (d : Pair) (r : Nat) :
    Counter.value (inverse d) (2*r)=inverse (Counter.value d (2*r)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ,Counter.value,Counter.value,Counter.value,Counter.value,ih,twice,twice]
    rfl

variable (c : Port) (x y z : Word)

private theorem sameDates (m : y.length=z.length)
    {u v : Bank} (e : u.length=v.length) (l : Bank) (n : Nat) :
    lowAt c x z v l n=lowAt c x y u l n ∧ highAt c x z v l n=highAt c x y u l n := by
  unfold lowAt highAt sweepAt Port.offset launch
  rw [sync e,m]
  exact ⟨rfl,rfl⟩

variable {l r : Bank} {d : Pair}

theorem cross (e : c.accept x=false) (m : y.length=z.length)
    (a : c.code x y=Counter.seed (l++d::r)) (f : c.code x z=Counter.seed (l++inverse d::r))
    (n : Nat) :
    let w := l++d::r
    let u := lowAt c x y w l (2*n)
    let v := highAt c x y w l (2*n)
    let h := highAt c x y w l (2*n+1)
    let bit := (Counter.value d (2*n)).1
    2*n<time c.task x y u ∧
    Distinct c.task x y z u ∧
    Writes c.task x y v bit ∧ Writes c.task x z v bit ∧
    Distinct c.task x y z h := by
  have q := increment c x y e a (2*n)
  have t := operands c x z e f (2*n)
  have s := operands c x z e f (2*n+1)
  have g : (l++d::r).length=(l++inverse d::r).length := by simp
  have v := sameDates c x y z m g l (2*n)
  have u := sameDates c x y z m g l (2*n+1)
  dsimp only at t s
  rw [v.1,v.2,alternating] at t
  rw [u.2,Counter.value,alternating] at s
  obtain ⟨k,_,_,p,b,_,j⟩ := q
  refine ⟨k,separate c.task x y z e m p.2.2.1 t.1.2.2.1 ?_,b,t.2,
    separate c.task x y z e m j.2.2.1 s.2.2.2.1 ?_⟩
  · simp [inverse]
  simp [Counter.inc,inverse]

def selected (y : Word) : Pair := (((y[0]?).getD false),((y[1]?).getD false))
def tandem (f : Word → Bool) := meter f [fun _ y => selected y]
def two (d : Pair) := [d.1,d.2]

theorem tandemCode (f : Word → Bool) (d : Pair) :
    (tandem f).code x (two d)=Counter.seed [d] := rfl

theorem paired (f : Word → Bool) (e : f x=false) (d : Pair) (n : Nat) :
    let s := tandem f
    let u := lowAt s x (two d) [d] [] (2*n)
    let v := highAt s x (two d) [d] [] (2*n)
    let h := highAt s x (two d) [d] [] (2*n+1)
    let bit := (Counter.value d (2*n)).1
    2*n<time s.task x (two d) u ∧
    Distinct s.task x (two d) (two (inverse d)) u ∧
    Writes s.task x (two d) v bit ∧ Writes s.task x (two (inverse d)) v bit ∧
    Distinct s.task x (two d) (two (inverse d)) h :=
  cross (l:=[]) (d:=d) (r:=[]) (tandem f) x (two d) (two (inverse d)) e rfl
    (tandemCode x f d) (tandemCode x f (inverse d)) n

end Rule30.ForwardLoom.Bobbin.Weft
