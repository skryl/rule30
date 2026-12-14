import Rule30.Crossing.BankPass

/-!
One six-cell packet is preloaded, written, then used in place as
the input of a second write. The two writes update different cells.
The receiver of the second write launches the next round.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)

def command (a b : Bool) : Op := ⟨70,105,
  if b then
    if a then 0x1249ee38ef125eef43f7444fe8f else 0x1249ee38ef125ee9b8ef590305c
  else
    if a then 0x1198ba494f7d24682949ab8896e else 0x1198ba494f7d246e44617caee88,0⟩

def bridge (a b : Bool) : Op := ⟨67,105,
  if b then
    if a then 0xc00a2a283d81723b8693ee5979 else 0xc00a2a283d81726ca83a32eea5
  else
    if a then 0xf6fe980751ac0d75670d4adc42 else 0xf6fe980751ac0d2cedc9bb227d,0⟩

def gate : Op := ⟨35,46,0x212421204401,0⟩

def suffix (b d : Bool) : Bool := b && d
def tag (a d k : Bool) := (if k then 0x1aae else 0x5c6e) + a.toNat+16*d.toNat
def Mark (x : Row) (a d k : Bool) :=
  gate.Present x ∧ Has x 0 15 (tag a d k)
def pulse (x : Row) (q : Bool) := x 0 = q
def prep (x : Row) := atSite (front x 24) (-59)
def first (x : Row) := atSite (front x 32) (-59)
def second (x : Row) := front x 8
def finish (x : Row) := atSite (front x 27) (-46)

private def allCuts (a b : Bool) : List Bool :=
  if b then
    if a then [true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
    else [true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false]
  else
    if a then [true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
    else [false,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false]

private def restCuts (a b : Bool) : List Bool :=
  if b then
    if a then [false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
    else [false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false]
  else
    if a then [true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
    else [false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false]

theorem protectedCommand (a b : Bool) : Protected (command a b) :=
  protects (bs:=allCuts a b) (by cases a <;> cases b <;> decide)
    (by cases a <;> cases b <;> decide +kernel)

theorem protectedBridge (a b : Bool) : Protected (bridge a b) :=
  protects (bs:=restCuts a b) (by cases a <;> cases b <;> decide)
    (by cases a <;> cases b <;> decide +kernel)

theorem protectedGate : Protected gate :=
  protects (bs:=[false,true,true,true,true,true,true,true,true,true,true,true,false])
    (by decide) (by decide +kernel)

variable {x : Row} {a b d k u v q : Bool}

theorem launch (cmd : (command a b).Present x) (h : Switch.bank x false v) :
    (bridge a b).Present (front x 3) := by
  have z : Has x (-105) (105+6)
      (join 1 105 (command a b).bits (Switch.packet false v)) :=
    Has.append cmd (by rw [show -(105:Int)+↑(105:Nat)=0 by omega];exact h)
  have p := (z.after (m:=105) 3 (by decide)).replace
    (m:=105) (b:=(bridge a b).bits) (by decide)
    (by cases a <;> cases b <;> cases v <;> decide +kernel)
  intro i hi
  rw [p _ hi,front]
  congr 1;change _= -(105:Int)+_+_;omega

theorem changed (cmd : (command a b).Present x) (h : Switch.bank x false v)
    (r s t : Bool) :
    (bridge a b).Present (Switch.result x r s t) ∧
    pulse (Switch.result x r s t) (Switch.payload v r s t) := by
  refine ⟨?_,by simpa [pulse,Switch.message,Switch.payload] using (h.writes r s t).2.2.2⟩
  intro i hi
  rw [← Switch.clean x r s t _ (by change -(105:Int)+↑i < 0;change i < 105 at hi;omega)]
  exact launch cmd h _ hi

private def preCuts (b q : Bool) : List Bool :=
  if !b then [true,true,true,true,true,true,true,true] else
  if q then [true,false,true,true,true,true,false,false,true,true]
  else [false,true,true,true,true,false,true,false,true,true]

private def cuts (b q : Bool) : List Bool :=
  if b then
    if q then [true,false,true,true,true,true,false,true,true,true,true,true]
    else [false,true,true,true,true,false,true,true,true,true,true,true]
  else
    if q then [true,true,true,false,false,true,true,true,true,true,true,true]
    else [true,true,true,false,true,true,true,true,true,true,false,true]

private def input (a b q : Bool) := join 1 105 (bridge a b).bits q.toNat

private theorem assembled (cmd : (bridge a b).Present x) (h : pulse x q) :
    Has x (-105) 106 (input a b q) := by
  apply Has.append (n:=105) (m:=1) cmd
  intro i hi
  rw [show i=0 by omega,show -((bridge a b).width:Int)+↑(105:Nat)+↑(0:Nat)=0 by change -(105:Int)+_+_=0;omega,
    show x 0=q from h]
  cases q <;> decide

theorem preload (cmd : (bridge a b).Present x) (h : pulse x q) :
    Switch.bank (prep x) a b := by
  have p := (sound (w:=52)
    (z:=evolve (input a b q) 24) (assembled cmd h) (bs:=preCuts b q)
    (by cases a <;> cases b <;> cases q <;> decide +kernel)).1
  rw [show elapsed (preCuts b q)=24 by cases b <;> cases q <;> decide] at p
  have z : Has (front x 24) (-59) 6 (evolve (input a b q) 24 >>> 46) := by
    intro i hi
    rw [Nat.testBit_shiftRight,p _ (by omega)]
    congr 1;omega
  have r := z.replace (m:=6) (b:=Switch.packet a b) (by decide)
    (by cases a <;> cases b <;> cases q <;> decide +kernel)
  intro i hi
  simpa [prep,atSite] using r i hi

theorem delivered (cmd : (bridge a b).Present x) (h : pulse x q) :
    Mark (first x) a (b ^^ q) (suffix b (b ^^ q)) := by
  let y := join 1 46 gate.bits (tag a (b ^^ q) (suffix b (b ^^ q)))
  have p := (sound (w:=46+15) (z:=y) (assembled cmd h) (bs:=cuts b q)
    (by unfold y;cases a <;> cases b <;> cases q <;> decide +kernel)).1
  rw [show elapsed (cuts b q)=32 by cases b <;> cases q <;> decide] at p
  obtain ⟨r,s⟩ := p.split
  constructor
  · intro i hi
    rw [r _ hi,first,atSite]
    congr 1;change _ = -59+(-(46:Int)+_);omega
  intro i hi
  rw [s _ hi,first,atSite]
  congr 1;omega

end Rule30.PhaseReader.Memory.Route.Double
