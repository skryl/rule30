import Rule30.GridDelayRunning

/-!
The pulse chooses the first instruction with one cell. At T+3 the
high bit has flipped. The low pair has incremented or complemented.
The same selector position already holds the next instruction. The
extra bit between the pair and the high cell says whether the newly
written pair is nonzero.
-/
namespace Rule30.Grid.DelayWord.Instruction
open Ruler (frame)
open HiddenTile (Strip)
open ForwardLoom.Weave (tip)
open Running (state tick count)
open Supply (row time)

def low (y : Row) := 2*(y (-5)).toNat+(y (-4)).toNat
def high (y : Row) := y (-7)
def flag (y : Row) := y (-6)
def extra (y : Row) := y (-8)
def command (y : Row) := y (-3)
def applyBit (y : Row) (c : Bool) := frame (replace y (-3) c) 1
def first (b : Nat) (s : Bool) := if s then 3-b%4 else (b+1)%4
def second (b : Nat) (s : Bool) := if s then 3-b%4 else (4-b%4)%4
def Valid (y : Row) := flag y=decide (low y≠0) ∧ y (-2)=false

def entered (x u v : Word) (k : Nat) := frame (row x u v k 1) (time x u v k+2)
def middle (x u v : Word) (k : Nat) := frame (row x u v k 1) (time x u v k+3)
def input (x u v : Word) (k : Nat) := count (Running.turns x u v k)

def packet (s : Bool) (m : Nat) :=
  Receiver.evolved 2 (2^7*tip s+state (tick s (m%8)))
def chosen (s : Bool) (m : Nat) (c : Bool) :=
  if c=s then packet s m else packet s m ^^^ 16

set_option maxRecDepth 2048 in
set_option maxHeartbeats 6000000 in
theorem table : ∀ (s : Bool) (m : Fin 8) (c : Bool),
    let z := HiddenTile.tick (chosen s m.val c)
    let b := count m.val
    (packet s m.val).testBit 4=(!s) ∧
    z.testBit 0=decide (b<4) ∧ z.testBit 1=decide (first b c≠0) ∧
    2*(z.testBit 2).toNat+(z.testBit 3).toNat=first b c ∧
    z.testBit 4=c ∧ z.testBit 5=false := by
  decide +kernel

theorem load (x u v : Word) (l : x.length=u.length) (k : Nat) :
    Strip (entered x u v k) (-7) 37 (packet (Drift.direction v) (Running.turns x u v k)) := by
  let s := Drift.direction v
  let m := Running.turns x u v k
  let t := time x u v k
  let y := row x u v k 1
  have g := Supply.ready x u v l k 1
  have w : Strip (frame y t) ((0:Int)-↑(7:Nat)) 7 (state t) := by
    intro i h
    rw [Supply.contact_wait g (Supply.original x u v k 1) _ (Nat.le_refl _) _
      (by omega)]
    exact Running.time_state t i h
  have z := HiddenTile.Pace.join w g.2 (Receiver.small (a:=98) (n:=7) (by decide) t)
  have q := Receiver.cone z 2
  have b : state t=state (tick s (m%8)) := by
    unfold t
    rw [Running.arrives]
    exact Running.reduced s m 0
  rw [←Ruler.add,b] at q
  exact q

theorem code_bit (x u v : Word) (l : x.length=u.length) (k : Nat) :
    command (entered x u v k)=(!Drift.direction v) :=
  (Supply.write x u v l k 1).2.1

theorem fixed (y : Row) : applyBit y (command y)=frame y 1 := by
  have h : replace y (-3) (command y)=y := by
    funext i
    by_cases e : i= -3
    · rw [e,replace,if_pos rfl,command]
    rw [replace,if_neg e]
  rw [applyBit,h]

theorem patch {y : Row} {s : Bool} {m : Nat} (g : Strip y (-7) 37 (packet s m))
    (h : command y=(!s)) (c : Bool) :
    Strip (replace y (-3) (!c)) (-7) 37 (chosen s m c) := by
  by_cases e : c=s
  · have f : replace y (-3) (!c)=y := by
      funext i
      by_cases b : i= -3
      · rw [b,replace,if_pos rfl,e]
        exact h.symm
      rw [replace,if_neg b]
    rw [f,chosen,if_pos e]
    exact g
  have f : replace y (-3) (!c)=Receiver.flip y (-3) := by
    funext i
    rw [replace,Receiver.flip]
    split
    · have u : (!c)=s := by cases c <;> cases s <;> simp_all
      rw [u,show i= -3 by assumption,show y (-3)=(!s) from h,Bool.not_not]
    rfl
  rw [f,chosen,if_neg e]
  exact Receiver.toggle g 4

/-- Set just the selector at T+2 in a diagnostic copy. Both choices
work from either incoming pulse, with every other cell untouched. -/
theorem choose (x u v : Word) (l : x.length=u.length) (k : Nat) (c : Bool) :
    let y := applyBit (entered x u v k) (!c)
    Valid y ∧ low y=first (input x u v k) c ∧
      high y=decide (input x u v k<4) ∧ command y=c := by
  let m := Running.turns x u v k
  let s := Drift.direction v
  have q := patch (load x u v l k) (code_bit x u v l k) c
  have z := Receiver.cone q 1
  have f := table s ⟨m%8,by omega⟩ c
  dsimp only at f
  have r : chosen s (m%8) c=chosen s m c := by simp [chosen,packet]
  rw [r,show count (m%8)=count m by unfold count;omega] at f
  dsimp only [Valid,low,flag,high,command,applyBit,input]
  have a0 := z 0 (by decide)
  have a1 := z 1 (by decide)
  have a2 := z 2 (by decide)
  have a3 := z 3 (by decide)
  have a4 := z 4 (by decide)
  have a5 := z 5 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a0
  rw [show -7+↑(1:Nat)=(-6:Int) by omega] at a1
  rw [show -7+↑(2:Nat)=(-5:Int) by omega] at a2
  rw [show -7+↑(3:Nat)=(-4:Int) by omega] at a3
  rw [show -7+↑(4:Nat)=(-3:Int) by omega] at a4
  rw [show -7+↑(5:Nat)=(-2:Int) by omega] at a5
  rw [a0,a1,a2,a3,a4,a5]
  obtain ⟨_,u0,u1,u2,u3,u4⟩ := f
  exact ⟨⟨u1.trans (congrArg (fun b => decide (b≠0)) u2.symm),u4⟩,u2,u0,u3⟩

theorem first_action (x u v : Word) (l : x.length=u.length) (k : Nat) :
    let y := middle x u v k
    let b := input x u v k
    Valid y ∧ low y=first b (Drift.direction v) ∧
      high y=decide (b<4) ∧ command y=Drift.direction v := by
  have h := choose x u v l k (Drift.direction v)
  dsimp only at h
  rw [←code_bit x u v l k,fixed,entered,←Ruler.add] at h
  exact h

end Rule30.Grid.DelayWord.Instruction
