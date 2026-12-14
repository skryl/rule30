import Rule30.Crossing.Targets

/-!
Every destination now has two independently chosen initial bits.
The 42-cell command represents them as an ordinary six-cell packet
on the destination rays at tick 5. Tick 28 writes back to those rays.
One destination retains its old value. The freshly written pair is
the input of the next round.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Packet Plan.Packed Routing Strip
open Switch (Pair packet tap result deliver)

def command (a b : Bool) : Op :=
  ⟨28,42, (if b then 0x20f1296117c else 0x20f12971953) ^^^ (!a).toNat,0⟩

def rest (a b u : Bool) : Op :=
  ⟨25,42, (if b then (if u then 0x19158e48fdb else 0x1d158e48fdb)
    else (if u then 0x19158e5566d else 0x1d158e5566d)) ^^^ (!a).toNat,0⟩

def update (u v a b : Bool) : Pair :=
  (a ^^ (u && v && b), b ^^ (!u && v))

private def main (b : Bool) : List Bool :=
  if b then [true,true,true,true,true,true,true,true,true,false]
  else [false,true,true,true,true,true,false,true,true,false,false,true]
private def left (b u : Bool) : List Bool :=
  if b then
    if u then [false,false,true,true,true,true,false,true,true,true,false]
    else [true,false,true,true,false,true,true,true,true,false,false]
  else
    if u then [false,false,true,true,true,true,false,false,true,true,true]
    else [true,false,true,true,true,true,true,true,true]
private def pass (q : Bool) : List Bool :=
  if q then [true,false,true,true,true,true,true,true,true]
  else [false,true,true,true,true,true,true,true,true]

theorem safe (a b : Bool) : Protected (command a b) :=
  protects (bs:=main b) (by cases b <;> cases a <;> decide)
    (by cases b <;> cases a <;> decide +kernel)

theorem guard (a b u : Bool) : Protected (rest a b u) :=
  protects (bs:=left b u) (by cases b <;> cases u <;> cases a <;> decide)
    (by cases b <;> cases u <;> cases a <;> decide +kernel)

variable {x : Row} {a b u v : Bool}

theorem before (cmd : (command a b).Present x) (h : Switch.bank x u v) (d e f : Bool) :
    (rest a b u).Present (result x d e f) := by
  have z : Has x (-42) (42+6) (join 1 42 (command a b).bits (packet u v)) :=
    Has.append cmd (by rw [show -(42:Int)+↑(42:Nat)=0 by omega];exact h)
  have p := (z.after (m:=42) 3 (by decide)).replace
    (m:=42) (b:=(rest a b u).bits) (by decide)
    (by cases a <;> cases b <;> cases u <;> cases v <;> decide +kernel)
  intro i hi
  rw [← Switch.clean x d e f _ (by change -(42:Int)+↑i < 0;change i < 42 at hi;omega)]
  rw [p _ hi,front]
  congr 1;change _= -(42:Int)+_+_;omega

theorem preloaded (cmd : (command a b).Present x) :
    Switch.bank (atSite (front x 5) (-42)) a b := by
  have p := (cmd.after (m:=6) 5 (by change _≤42;decide)).replace
    (m:=6) (b:=packet a b) (by decide) (by cases a <;> cases b <;> decide +kernel)
  intro i hi
  rw [p _ hi,atSite,front]
  congr 1;change -(42:Int)+_+_= _;omega

theorem armed (cmd : (command a b).Present x) (h : Switch.bank x u v) (d e f : Bool) :
    Switch.bank (atSite (front (result x d e f) 2) (-42)) a b := by
  have p := ((before cmd h d e f).after (m:=6) 2 (by change _≤42;decide)).replace
    (m:=6) (b:=packet a b) (by decide)
    (by cases a <;> cases b <;> cases u <;> decide +kernel)
  intro i hi
  rw [p _ hi,atSite,front]
  congr 1;change -(42:Int)+_+_= _;omega

theorem restored (cmd : (command a b).Present x) (h : Switch.bank x u v) (d e f : Bool) :
    Same ((command a b).turn x) (deliver x d e f) 0 := by
  have z := before cmd h d e f
  have right := Switch.clean x d e f
  have e' := guard a b u z (y:=front x 3) (fun i hi => (right i hi).symm)
  rw [Connect.turn_eq,Connect.turn_eq,← combine] at e'
  rw [Connect.turn_eq]
  exact fun i hi => (e' i hi).symm

theorem written (cmd : (rest a b u).Present x) {q : Bool} (bit : x 0 = q) :
    let p := update u (u ^^ q) a b
    Switch.bank (Switch.after x) p.1 p.2 := by
  have h : Has x 0 1 q.toNat := by
    intro i hi
    rw [show i=0 by omega,show (0:Int)+↑(0:Nat)=0 by omega,bit]
    cases q <;> decide
  exact moved cmd h (bs:=pass q) (by cases q <;> decide)
    (by cases a <;> cases b <;> cases u <;> cases q <;> decide +kernel)

theorem delivered (cmd : (command a b).Present x) (h : Switch.bank x u v) (d e f : Bool) :
    let p := update u (Switch.payload v d e f) a b
    Switch.bank (deliver x d e f) p.1 p.2 := by
  have z := written (before cmd h d e f) (h.writes d e f).2.2.2
  rw [show (u ^^ Switch.message u v d e f) = Switch.payload v d e f by
    simp [Switch.message,Switch.payload,Bool.xor_assoc]] at z
  exact z

theorem untouched (u v a b : Bool) :
    let p := update u v a b
    (if u then p.2 else p.1) = (if u then b else a) := by
  cases u <;> simp [update]

end Rule30.PhaseReader.Memory.Route.Banks
