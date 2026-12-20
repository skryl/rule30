import Rule30.GridRevisitMajorityTreeRead

/-!
The addressed contact renews the original OR and carry interface, so changing just that contact at runtime controls later behavior.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

def raw (l : Program) (u : Input) := Script.raw (ops l) (supply l u)
def drift (a s : Nat) := 12*(3+14*(a+1)+s)
def cut (a : Nat) := Script.port (a+1)

theorem afterWire (r l : Program) (u : Input) (i : Nat) :
    supply (r++l) u (i+(ops r).length)=supply l u i := by
  rw [opLength,supply,supply,sourceWire,sourceWire,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel]

theorem Site.trigger (h : Site l u 0 n α γ) :
    let y:=steps (raw l u) (drift α γ)
    Mark y (cut α) (Edge.wide (u n)) ∧
      ∃s,drop y (cut α)=Lookup.load true (u (n+1)) (Edge.tailOps s) := by
  obtain ⟨r,l,k,rfl,rfl,v,rfl⟩ := h
  have f := v.valid (entry n++l)
  let a := supply (r++(entry n++l)) u
  let q := fun i=>a (i+(ops r).length)
  let s := Signed.stock (ops l) (fun i=>q (i+4)) Script.blank
  rw [List.append_assoc]
  have z : ops (r++(entry n++l))=ops r++(record++ops l) := by simp [ops,entry,record]
  dsimp only
  rw [raw,z,Script.raw,Script.join]
  obtain ⟨w,x⟩ := Logic.initRun (Signed.stock (ops r) a (Signed.stock (record++ops l) q Script.blank))
  obtain ⟨g,y⟩ := execute (c:=3) (k:=0) (n:=72) (by decide) w f.1 x
  rw [Holds,f.2,show (2*(3+14*(ops r).length)+k)/2=3+14*(ops r).length+k/2 by omega] at g
  have input : Signed.stock (record++ops l) q Script.blank=
      load false (u n) (load true (u (n+1)) (Edge.tailOps s)) := by
    have e : Signed.stock (record++ops l) q Script.blank =
        load false (q 0) (load true (q 1)
          (Signed.load false (q 2) (Signed.load true (q 3) s))) := rfl
    have t (i : Nat) : q i=supply (entry n++l) u i := afterWire r _ _ _
    rw [e,t,t,t,t];rfl
  obtain ⟨b,c⟩ := Edge.launch (by omega) g (y.trans input)
  rw [Edge.shift] at c
  rw [show cut r.length=72+246*(ops r).length+246 by unfold cut Script.port;rw [opLength];omega,
    show drift r.length (k/2)=12*(3+14*(ops r).length+k/2+14) by unfold drift;rw [opLength];omega]
  exact ⟨b,_,c⟩

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
