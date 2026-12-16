import Rule30.DoubleRelayBobbinTrackSoloFenceReefAnswer

/-! Two fixed terminal commands on the ternary processor. They transfer the live result into the second channel without an assumption on the unused eastern material. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply
open Routing Packet
open Script (atSite location code token Holds)

def firstOp : Op := ⟨6,9,0x6,6⟩
def secondOp : Op := ⟨6,9,0x9f,5⟩

theorem firstSafe : firstOp.Safe := by constructor <;> decide +kernel
theorem secondSafe : secondOp.Safe := by constructor <;> decide +kernel

def tail := firstOp.load (secondOp.load (Script.field []))

variable {x y : Row} {d : Int} {b : Bool} {n : Nat}

private theorem shift (a : Op) (e : a.ticks=6) (f : a.width=9) (x : Row) (d : Int) :
    a.turn (atSite x d)=atSite (run x 6) (d-3) := by
  funext i
  rw [Op.turn,e,f,location,atSite,show d+(i+↑(6:Nat)-↑(9:Nat))=d-3+i by omega]

private theorem issue {a : Op} (safe : a.Safe) (e : a.ticks=6) (f : a.width=9)
    (h : Op.LeftEq (atSite x d) (a.load y)) :
    Has x (d-9) 9 a.bits ∧ Op.LeftEq (atSite (run x 6) (d-3)) y := by
  obtain ⟨l,r⟩ := Op.readied safe h
  rw [shift a e f] at r
  rw [Op.Present,f] at l
  refine ⟨fun i k=>?_,r⟩
  rw [l i k,atSite,show d+(-↑(9:Nat)+↑i)=d-9+↑i by omega]

/-- The two commands 0x006 and 0x09f force the same front on both
branches and disjoint information in the trailing cells. -/
theorem couple (h : Op.LeftEq (atSite x d) tail)
    (s : Holds x d (token b)) :
    Base (run x 12) (d-6) ∧ Slot (run x 12) (d-6) 8 (sent b) := by
  have c : Slot x d 3 [code (token b)] := by
    refine ⟨_,List.mem_singleton_self _,?_⟩
    intro i k
    simpa [atSite] using s i k
  obtain ⟨l,r⟩ := issue firstSafe rfl rfl (y:=secondOp.load (Script.field [])) h
  obtain ⟨u,v⟩ := issue secondSafe rfl rfl r
  have m : Slot (run x 6) (d-3) 6 (mid b) := by
    rw [show d-3=d-↑(9:Nat)+↑(6:Nat) by omega]
    exact c.pass l (by decide) (firstCode b)
  have p : Slot (run (run x 6) 6) (d-3-3) 8 (sent b) := by
    rw [show d-3-3=d-3-↑(9:Nat)+↑(6:Nat) by omega]
    exact m.pass u (by decide) (secondCode b)
  rw [show 12=6+6 by decide,run_add,show d-6=d-3-3 by omega]
  exact ⟨Script.Ready.stop v,p⟩

def field : List Script.Cmd → Row
  | [] => tail
  | c::cs => (Script.op c).load (field cs)

def Ready (x : Row) (d : Int) (cs : List Script.Cmd) :=
  Op.LeftEq (atSite x d) (field cs)

variable {c : Script.Cmd} {cs bs : List Script.Cmd} {q : Script.Token}

theorem Ready.next (h : Ready x d (c::cs)) :
    (Script.op c).Present (atSite x d) ∧ Ready (run x 6) (d-3) cs := by
  have e := Op.readied (Script.safe c) (x:=atSite x d) (y:=field cs) h
  rw [Script.turn] at e
  exact e

theorem Ready.prefix (h : Ready x d (cs++bs)) (s : Holds x d q) :
    let z := run x (Script.ticks cs)
    let j := d-Script.drift cs
    Ready z j bs ∧ Holds z j (Script.eval cs q) := by
  induction cs generalizing x d q with
  | nil => simpa [Script.ticks,Script.drift,run,Script.eval] using And.intro h s
  | cons c cs ih =>
    rw [List.cons_append] at h
    dsimp only
    rw [Script.ticks,Script.drift,List.length_cons,
      show 6*(cs.length+1)=6+Script.ticks cs by unfold Script.ticks;omega,
      show d-3*↑(cs.length+1)=d-3-Script.drift cs by unfold Script.drift;omega,
      run_add,Script.eval]
    exact ih h.next.2 (s.after h.next.1)

theorem Ready.send (h : Ready x d cs) (s : Holds x d q)
    (a : Script.eval cs q=token b) :
    let z := run x (Script.ticks cs+12)
    let j := d-Script.drift cs-6
    Base z j ∧ Slot z j 8 (sent b) := by
  have w := Ready.prefix (cs:=cs) (bs:=[]) (by simpa using h) s
  dsimp only at *
  rw [a] at w
  rw [run_add]
  exact couple w.1 w.2

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
