import Rule30.GridRevisitMajorityPromoteGate

/-!
A finite signed program followed by an independent final operand. Two initial blank exteriors suffice.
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

namespace Promote
open Ripple (history)
variable {q : Bool} {z : Nat}

open Script (center blank)
variable {p : List Op} {u : Input}

def socket (m : Nat) := 248+246*m
def level (m k : Nat) := 6+7*m+k/4
def high (k : Nat) := bit (k/2)
def source (p : List Op) (u : Input) (a : Bool) :=
  Logic.init (Signed.stock p u (load a blank))
def image (p : List Op) (u : Input) (a : Bool) :=
  Rec.concat (steps (source p u false) 8) (socket p.length) (Rec.concat (face a).testBit 15 blank)
def row (p : List Op) (u : Input) (a : Bool) : Row :=
  HiddenTile.Fir.view (RingScan.row (image p u a)) (-↑(center p.length))

theorem arithmetic (m k : Nat) :
    (2*(3+14*m)+k)/2+9=2*level m k+(high k).toNat ∧ bit (2*(3+14*m)+k)=bit k := by
  have h := recover (k/2)
  unfold number at h
  constructor
  · unfold level high;omega
  unfold bit
  rw [show (2*(3+14*m)+k)%2=k%2 by omega]

theorem arrive (l : Safe p u 0) (a : Bool) :
    Arrives (source p u a) (socket p.length) (level p.length (value p u 0))
      (high (value p u 0)) (bit (value p u 0)) a := by
  obtain ⟨g,f⟩ := Logic.initRun (Signed.stock p u (load a blank))
  obtain ⟨h,d⟩ := execute (c:=3) (k:=0) (n:=72) (by decide) g l f
  rw [Holds,(arithmetic _ _).2] at h
  rw [show socket p.length=72+246*p.length+176 by unfold socket;omega]
  exact bridge (by omega) h d (arithmetic _ _).1

private theorem laid (p : List Op) (u : Input) :
    Prefix (fun s=>Logic.init (Signed.stock p u s)) (Script.port p.length) := by
  have w : Prefix (Signed.stock p u) (246*p.length) := by
    induction p generalizing u with
    | nil => exact ⟨fun _=>by funext i; simp [drop,stock],fun _ _ i h=>(Nat.not_lt_zero i h).elim⟩
    | cons o p ih =>
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact (o.fixed (u 0)).thenDo (ih _)
  exact Logic.boot.thenDo w

theorem cell (l : Safe p u 0) (a : Bool) (i : Nat) (h : i<socket p.length+15) :
    image p u a i=steps (source p u a) 8 i := by
  by_cases c : i<socket p.length
  · rw [image,Rec.concat,if_pos c]
    have eq : ∀j<socket p.length,source p u false j=source p u a j := by
      intro j r
      by_cases z : j<Script.port p.length
      · exact (laid p u).same _ _ _ z
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (by omega : Script.port p.length≤j)
      change drop (source p u false) (Script.port p.length) w=
        drop (source p u a) (Script.port p.length) w
      rw [source,source,(laid p u).endAt,(laid p u).endAt,load,load]
      exact Field.early _ _ _ _ (by rw [show Field.width wire=176 by rfl]; unfold socket Script.port at *; omega)
    exact Machine.Fixed.tickSame eq 8 i c
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : socket p.length≤i)
  have g : drop (image p u a) (socket p.length)=Rec.concat (face a).testBit 15 blank :=
    Rec.tail _ _ _
  have z := congrFun g j
  rw [drop,Rec.concat,if_pos (by omega)] at z
  exact z.trans ((arrive l a).primed (Nat.zero_le _) j (by omega)).symm

theorem ray (l : Safe p u 0) (a : Bool) (t : Nat) (h : i<15) :
    Rule30.run (row p u a) t (↑(center p.length)+↑t-↑(socket p.length+i:Nat))=
      steps (source p u a) (8+t) (socket p.length+i) := by
  have e := Machine.Fixed.tickSame (cell l a) t (socket p.length+i) (by omega)
  have y := congrFun (run_eq (image p u a) t) (socket p.length+i)
  rw [atTime,Cascade.frame,e,←steps_add] at y
  rw [row,HiddenTile.Fir.view_run,HiddenTile.Fir.view,←y]
  congr 1
  omega

end Promote
end Signed

end Rule30.Grid.Revisit.Majority
