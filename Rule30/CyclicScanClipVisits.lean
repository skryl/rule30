import Rule30.CyclicScanClipSource

/-! Every source head and append is sampled at common physical sites. Each complete appended block is recovered on the next pass, for every visit of one infinite orbit. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def tick (k : Nat) := period*k
def visit (x : Row) (j : Nat) := run x (tick j)
def seen (x : Row) (j : Nat) := read (visit x j)
def sent (x : Row) (j : Nat) := showWord (visit x j)
def seed (m : Nat) (z : Bits) := Shuttle.seed (feed m) (store z)
def At (x : Row) (m j : Nat) (z : Bits) := Shuttle.Live x (feed m) j (store z)

variable {m j : Nat} {x y : Row} {z : Bits}

theorem visitAdd (x : Row) (j k : Nat) : visit x (j+k)=visit (visit x j) k := by
  rw [visit,tick,Nat.mul_add,run_add]
  rfl

theorem At.prepared (h : At x m j z) :
    Active (active m j) x (Shuttle.stock (feed m) (j+1)) z :=
  Shuttle.Live.prepared h

theorem At.pins (h : At x m j z) :
    read x=block (active m j) z.1 ∧ showWord x=block (active m j) (!z.1) :=
  displayed (live:=active m j) (z:=z)
    (y:=tail (active m j) (Shuttle.stock (feed m) (j+1))) h.prepared

theorem At.next (h : At x m j z) :
    At (run x period) m (j+1) (rotate (active m j) z) :=
  transfer h.prepared

theorem At.set (h : At x m j z) (l : active m j=true) (u : Bool) :
    At (resume x u) m (j+1) (z.2,u) := by
  have g := h.prepared
  rw [l] at g
  exact replace g u

theorem visits (m : Nat) (z : Bits) (e : Row) (j : Nat) :
    At (visit (seed m z e) j) m j (state m z j) := by
  induction j with
  | zero =>
    rw [first]
    exact Shuttle.launch _ _ _
  | succ j ih =>
    rw [visitAdd,following]
    exact ih.next

theorem recorded (m : Nat) (z : Bits) (e : Row) (j : Nat) :
    seen (seed m z e) j=block (active m j) (state m z j).1 ∧
    sent (seed m z e) j=block (active m j) (!(state m z j).1) :=
  (visits m z e j).pins

theorem received (m : Nat) (z : Bits) (e : Row) (j : Nat) :
    seen (seed m z e) (j+span m)=sent (seed m z e) j := by
  rw [(recorded _ _ _ _).1,(recorded _ _ _ _).2,nextPass,active,Nat.add_mod_right]
  rfl

theorem every (m : Nat) (z : Bits) (e : Row) (j : Nat) :
    let x := seed m z e
    (∃s,current m z (3*j)=beginTape (seen x j++s) ∧
         current m z (3*j+3)=beginTape (s++sent x j)) ∧
    seen x (j+span m)=sent x j := by
  refine ⟨⟨rest m (state m z j) (j%span m),?_,?_⟩,received m z e j⟩
  · rw [evolution,queue,(recorded _ _ _ _).1]
    rfl
  rw [current,joinSteps,←current,evolution,queue,triple,(recorded _ _ _ _).2]
  rfl

end Rule30.CyclicScan.Clip
