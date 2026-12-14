import Rule30.QuickLibraryPulseAlarm
import Rule30.QuickLibraryPulseControl

/-!
An address and an old operand travel to an enabled selector as
an independent load writes a new operand. A hold senses the
selected location. The result is the next physical control.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Address
open Packet Plan.Packed

/-- Input masks are disjoint. The high continuation is unrestricted. -/
def input (a v : Bool) : Nat :=
  0x7d4 ^^^ (if a then 0x200 else 0) ^^^ (if v then 0x42 else 0)

def bus (a v d : Bool) (tag : Fin 3) :=
  (tag.val+1)*256 + 64*a.toNat + 8*v.toNat + 2*d.toNat

def choose (a v d : Bool) := if a then d else v

theorem masks (a v : Bool) :
    (input a v).testBit 9=(!a) ∧ (input a v).testBit 1=v ∧ (input a v).testBit 6=(!v) := by
  cases a <;> cases v <;> decide

variable {x : Row} {a v d : Bool} {tag : Fin 3}

private theorem loaded : ∀ a v d : Bool, Steer.Cone.anyOf 24
    (join 1 11 (Op.load false d).code (input a v)) 11 10
    (List.ofFn (bus a v d))=true := by decide +kernel

/-- This load writes d to site 1, while the old operand reaches
site 3 and the address reaches site 6. -/
theorem load (h : Issued x (.load false d)) (s : Has x 0 13 (input a v)) :
    ∃ tag, Has (run x 11) 0 10 (bus a v d tag) := by
  obtain ⟨b,hb,e⟩ := Steer.Cone.choices (h.append (m:=13) s) (loaded a v d)
  obtain ⟨tag,rfl⟩ := List.mem_ofFn.mp hb
  exact ⟨tag,e⟩

theorem sites (h : Has x 0 10 (bus a v d tag)) :
    x 0=false ∧ x 1=d ∧ x 3=v ∧ x 6=a := by
  have values : ∀ a v d : Bool, ∀ i : Fin 3,
      (bus a v d i).testBit 0=false ∧ (bus a v d i).testBit 1=d ∧
      (bus a v d i).testBit 3=v ∧ (bus a v d i).testBit 6=a := by decide
  have r := values a v d tag
  rw [h 0 (by decide),h 1 (by decide),h 3 (by decide),h 6 (by decide)] at r
  exact r

private theorem selected : ∀ a v d : Bool, ∀ tag : Fin 3,
    let raw := join 1 11 Op.hold.code (bus a v d tag)
    Steer.Cone.test 21 raw 11 1=true ∧ (evolve raw 11).testBit 0=(!choose a v d) := by
  decide +kernel

theorem select (h : Issued x .hold) (s : Has x 0 10 (bus a v d tag)) :
    run x 11 0=(!choose a v d) := by
  obtain ⟨ok,ans⟩ := selected a v d tag
  exact (Steer.Cone.sound (h.append (m:=10) s) ok 0 (by decide)).symm.trans ans

/-- The whole program continues, with no external changes between
the load, the addressed read, and the check of the new control. -/
theorem dispatch {p : Program} {w n : Nat}
    (write : p n=.load false d) (use : p (n+1)=.hold) (query : p (n+2)=.check)
    (s : Has (run (start p w) (11*n)) 0 13 (input a v)) :
    let x := start p w
    let y := run x (11*n+11)
    y 0=false ∧ y 1=d ∧ y 3=v ∧ y 6=a ∧
      run x (11*n+22) 0=(!choose a v d) ∧
      (alarm.fires (run x (11*n+22)) ↔ choose a v d=true) ∧
      ∀ t<22, ¬ alarm.fires (run x (11*n+t)) := by
  have h := issued p w n
  have u := issued p w (n+1)
  have k := issued p w (n+2)
  rw [write] at h
  rw [use,Nat.mul_succ,run_add] at u
  rw [query,show 11*(n+2)=11*n+22 by omega] at k
  obtain ⟨i,g⟩ := load h s
  obtain ⟨z,f,old,addr⟩ := sites g
  have out := select u g
  rw [←run_add,←run_add,show (11:Nat)+11=22 by decide] at out
  dsimp only
  rw [run_add (start p w) (11*n) 11]
  refine ⟨z,f,old,addr,out,?_,?_⟩
  · rw [k.report,out]
    simp
  intro t lt
  rw [exact_time]
  by_cases e : t=0
  · simp [e,write]
  by_cases q : t=11
  · rw [show (11*n+t)/11=n+1 by omega,use]
    simp
  exact fun bad => by have := bad.1; omega

end Rule30.Quick.Seven.Library.Pulse.Address
