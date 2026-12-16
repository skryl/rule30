import Rule30.DoubleRelayReelStock

/-!
Two adjacent Rule 110 cells with exterior bits 1,0. The command 49117
regenerates both cells every ten ticks. The two internal complemented
outputs admit independent single-cell perturbations, including both on
the same visit. The western program is independent of both bits.
-/
namespace Rule30.DoubleRelay.Reel.Sweep
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

abbrev Pair := Bool × Bool
def row (p : Pair) := field p.1 p.2 false
def pair (x : Row) (p : Pair) := Has x 0 7 (row p)
def update (l : Bool) (p : Pair) : Pair := (rule l p.1 p.2,rule p.1 p.2 false)
def xor (p m : Pair) : Pair := (p.1 ^^ m.1,p.2 ^^ m.2)
def blank : Pair := (false,false)
def command : Op := ⟨10,16,49117,8⟩
def stock : Stock := ⟨16,by decide,command.load,Routing.Op.preserve (o:=command)
  (by constructor <;> decide +kernel)⟩

def high (x : Row) (f : Bool) :=
  if f then Recurrent.toggle (run x 5) 3 else run x 5
def low (x : Row) (m : Pair) :=
  let y := run (high x m.1) 4
  if m.2 then Recurrent.toggle y (-4) else y
def advance (x : Row) (m : Pair) : Row := fun i => step (low x m) (i-6)
def decode (x : Row) : Pair := (x 6,x 3)

variable {x y : Row} {l a b f g : Bool} {p m : Pair}

theorem safe : command.Safe := by constructor <;> decide +kernel

theorem arithmetic (p : Pair) : update true p=(p.1 ^^ p.2,p.2) := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem raw (p : Pair) : update false p=(p.1 || p.2,p.2) := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem pair.read (d : pair x p) : decode x=p := by
  have e (p : Pair) : ((row p).testBit 6,(row p).testBit 3)=p := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  exact (Prod.ext (d 6 (by decide)).symm (d 3 (by decide)).symm).trans (e p)

theorem highOnly (x : Row) (i : Int) :
    high x true i≠run x 5 i ↔ i=3 := Recurrent.toggle_one _ _ _

theorem lowOnly (x : Row) (f : Bool) (i : Int) :
    low x (f,true) i≠run (high x f) 4 i ↔ i= -4 := Recurrent.toggle_one _ _ _

theorem plain (x : Row) : advance x blank=command.turn x := by
  funext i
  change run (run (run x 5) 4) 1 (i-6)=run x 10 (i+(10:Int)-16)
  rw [← run_add,← run_add,show i+(10:Int)-16=i-6 by omega]

theorem west (x : Row) (m : Pair) : LeftEq (advance x m) (command.turn x) := by
  rw [← plain]
  intro j hj
  change run (low x m) 1 (j-6)=run (low x blank) 1 (j-6)
  refine light_cone (fun i _ hi => ?_)
  have e : low x m i=run (high x m.1) 4 i := by
    cases e : m.2 <;> simp [low,e,Recurrent.toggle,show i≠ -4 by omega]
  rw [e]
  change _=run (run x 5) 4 i
  refine light_cone (fun h _ hu => ?_)
  cases e : m.1 <;> simp [high,e,Recurrent.toggle,show h≠3 by omega]

private def patch (v j : Nat) (f : Bool) := if f then v ^^^ (1 <<< j) else v
private def input (p : Pair) (r : Fin 16) := join 1 23 (join 1 16 49117 (row p)) r.val

private theorem check (p m : Pair) (r : Fin 16) :
    let v := patch (evolve (input p r) 5) 14 m.1
    let w := patch (evolve v 4) 3 m.2
    let z := xor (update true p) m
    v.testBit 14=(!z.1) ∧ w.testBit 3=(!z.2) ∧ agree 7 (evolve w 1) (row z)=true := by
  obtain ⟨a,b⟩ := p
  obtain ⟨f,g⟩ := m
  decide +revert +kernel

theorem contacts (h : command.Present x) (d : pair x p) (m : Pair) :
    let z := xor (update true p) m
    high x m.1 3=(!z.1) ∧ low x m (-4)=(!z.2) ∧ pair (advance x m) z := by
  change Has x (-16) 16 49117 at h
  obtain ⟨r,k⟩ := more (h.append d) 4
  have s : Has (run x 5) (-11) 17 (evolve (input p r) 5) :=
    k.after 5 (by decide)
  have u : Has (high x m.1) (-11) 17 (patch (evolve (input p r) 5) 14 m.1) := by
    cases e : m.1
    · exact s
    · exact Recurrent.changed s 14
  have v := u.after (m:=9) 4 (by decide)
  have w : Has (low x m) (-7) 9
      (patch (evolve (patch (evolve (input p r) 5) 14 m.1) 4) 3 m.2) := by
    unfold low
    dsimp only
    cases e : m.2
    · exact v
    · exact Recurrent.changed v 3
  obtain ⟨e,f,g⟩ := check p m r
  refine ⟨(u 14 (by decide)).symm.trans e,(w 3 (by decide)).symm.trans f,?_⟩
  have out := (w.after (m:=7) 1 (by decide)).replace (Nat.le_refl _) g
  intro i hi
  rw [out i hi,advance]
  change step (low x m) (-7+↑(1:Nat)+i)=step (low x m) (0+i-6)
  congr 1
  omega

/-- This identity reads the next actual state directly from the two
physical contacts, including a reversal of either or both. -/
theorem feedback (h : command.Present x) (d : pair x p) (m : Pair) :
    decode (advance x m)=(!high x m.1 3,!low x m (-4)) := by
  obtain ⟨l,r,o⟩ := contacts h d m
  rw [o.read,l,r]
  simp

theorem send (p0 : LeftEq x (command.load y)) (d : pair x p) (m : Pair) :
    LeftEq (advance x m) y ∧ pair (advance x m) (xor (update true p) m) := by
  obtain ⟨h,e⟩ := readied safe p0
  exact ⟨(west x m).trans e,(contacts h d m).2.2⟩

end Rule30.DoubleRelay.Reel.Sweep
