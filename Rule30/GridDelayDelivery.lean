import Rule30.GridDelayFreedom

/-!
When the live counter reaches the pulse at seven, the first update
produces zero. The second instruction writes its control twice on
the low pair. This new value reaches a further tape operand and
performs a half addition. Another independent tape bit is written
and restored one tick later.
-/
namespace Rule30.Grid.DelayWord.Delivery
open Instruction (middle input low high extra)
open Ruler (frame)
open HiddenTile (Strip)
open Supply (row time)

def stem := Reservoir.stem 1 10
def state (t : Nat) := Receiver.state 10 stem t
def afterThree (s : Bool) (m : Nat) :=
  Receiver.evolved 3 (2^10*ForwardLoom.Weave.tip s+state (Running.tick s (m%32)))
def panel (s c b : Bool) := b.toNat+2*(c ^^ s).toNat+4*c.toNat+128*s.toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem period : state 1088=stem := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem table : ∀ (s : Bool) (m : Fin 32), Running.count m.val=7 →
    let z := afterThree s m.val
    z%1024=panel s (z.testBit 2) (z.testBit 0) := by decide +kernel

theorem reduced (s : Bool) (m : Nat) :
    state (Running.tick s m)=state (Running.tick s (m%32)) := by
  rw [state,state,Receiver.wrapped (p:=1088) (by decide) (by decide) period,
    Receiver.wrapped (p:=1088) (by decide) (by decide) period (Running.tick s (m%32)),
    show Running.tick s m%1088=Running.tick s (m%32)%1088 by unfold Running.tick;omega]

theorem received (x u v : Word) (e : x.length=u.length) (k : Nat) :
    Strip (middle x u v k) (-10) 38 (afterThree (Drift.direction v) (Running.turns x u v k)) := by
  let s := Drift.direction v
  let m := Running.turns x u v k
  let t := time x u v k
  let y := row x u v k 1
  have g := Supply.ready x u v e k 1
  have w : Strip (frame y t) ((0:Int)-↑(10:Nat)) 10 (state t) := by
    intro i h
    rw [Supply.contact_wait g (Supply.original x u v k 1) _ (Nat.le_refl _) _ (by omega)]
    exact Reservoir.state 1 10 (.inr rfl) t i h
  have z := HiddenTile.Pace.join w g.2
    (Receiver.small (n:=10) (a:=stem) (by decide) t)
  have q := Receiver.cone z 3
  have b : state t=state (Running.tick s (m%32)) := by
    unfold t
    rw [Running.arrives]
    exact reduced s m
  rw [←Ruler.add,b] at q
  exact q

theorem layout (x u v : Word) (e : x.length=u.length) (k : Nat) (h : input x u v k=7) :
    let y := middle x u v k
    Strip y (-10) 10 (panel (Drift.direction v) (extra y) (y (-10))) := by
  let m := Running.turns x u v k
  let s := Drift.direction v
  have z := received x u v e k
  have a := z 0 (by decide)
  have b := z 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  rw [show (-10:Int)+↑(2:Nat)= -8 by omega] at b
  have q : Running.count (m%32)=7 := by
    change Running.count m=7 at h
    unfold Running.count at *;omega
  have p := table s ⟨m%32,by omega⟩ q
  dsimp only at p ⊢
  rw [show afterThree s (m%32)=afterThree s m by simp [afterThree]] at p
  rw [extra,b,a]
  exact z.trim (by decide) p

def sum (s c b : Bool) := (b ^^ (c || s)).toNat+2*(c && s).toNat+4*(c ^^ s).toNat
def reset (s c b : Bool) := b.toNat+2*(c || s).toNat

theorem arithmetic : ∀ (s c b : Bool),
    Receiver.evolved 3 (panel s c b)%16=sum s c b ∧
    Receiver.evolved 4 (panel s c b)%4=reset s c b ∧
    (sum s c b).testBit 0=(b ^^ (c || s)) ∧
    (sum s c b).testBit 1=(c && s) ∧ (sum s c b).testBit 2=(c ^^ s) ∧
    (reset s c b).testBit 0=b ∧ (reset s c b).testBit 1=(c || s) := by decide

theorem add {y : Row} {s c b : Bool} (g : Strip y (-10) 10 (panel s c b)) :
    frame y 3 (-8)=(c ^^ s) ∧ frame y 3 (-9)=(c && s) ∧
    frame y 3 (-10)=(b ^^ (c || s)) ∧
    frame y 4 (-9)=(c || s) ∧ frame y 4 (-10)=b := by
  obtain ⟨p,q,f0,f1,f2,g0,g1⟩ := arithmetic s c b
  have h := (Receiver.cone g 3).trim (m:=4) (by decide) p
  have j := (Receiver.cone g 4).trim (m:=2) (by decide) q
  exact ⟨(h 2 (by decide)).trans f2,(h 1 (by decide)).trans f1,
    (h 0 (by decide)).trans f0,(j 1 (by decide)).trans g1,(j 0 (by decide)).trans g0⟩

theorem ordinary (x u v : Word) (e : x.length=u.length) (k : Nat) (h : input x u v k=7) :
    let t := time x u v k
    let y := row x u v k 1
    let s := Drift.direction v
    let c := frame y (t+3) (-8)
    let b := frame y (t+3) (-10)
    low (frame y (t+3))=0 ∧ low (frame y (t+4))=3*s.toNat ∧
    frame y (t+6) (-8)=(c ^^ s) ∧ frame y (t+6) (-9)=(c && s) ∧
    frame y (t+6) (-10)=(b ^^ (c || s)) ∧
    frame y (t+7) (-9)=(c || s) ∧ frame y (t+7) (-10)=b := by
  have q := ((Instruction.zero_iff x u v e k).mpr h).1
  have p := (Instruction.run x u v e k).2.2.2.1
  have a := add (layout x u v e k h)
  unfold middle at q a
  rw [q,show ∀ s,Instruction.second 0 s=3*s.toNat by decide] at p
  rw [←Ruler.add,←Ruler.add] at a
  exact ⟨q,p,a⟩

theorem independent (u v : Word) (k : Nat) (c b : Bool) (l : u.length=5) :
    ∃ x : Word,x.length=u.length ∧ input x u v k=7 ∧
      middle x u v k (-8)=c ∧ middle x u v k (-10)=b := by
  obtain ⟨x,e,p,q,r,z⟩ := Instruction.all u v k 1 0 false c (fun _ => b) l
  have f := z 0 (by decide)
  rw [show Reservoir.tap 1 (0+2)= -10 from Reservoir.positions 1 2] at f
  exact ⟨x,e,(Instruction.zero_iff x u v e k).mp ⟨p,q⟩,r,f⟩

end Rule30.Grid.DelayWord.Delivery
