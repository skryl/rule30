import Rule30.TrackSpoolSpindlePortalShadeLatchRotorOddWall

/-!
Five positive copies of one selector control simultaneous XOR on both
live bits. Both branches leave exactly the same continuation. An
arbitrary eight-state program can follow, or the new high bit can
gate all later complements on a fixed background.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 7500
set_option maxHeartbeats 12000000

namespace Shade.Latch.Rotor.Odd
variable {s x : Tape} {a b c : Bool} {n : Nat}

def bits (c : Bool) := 0x31a0c4+0x112a*c.toNat
def history := digits "212121200012120"
def choose (c : Bool) (s : Tape) := plate (bits c) 22 history s

theorem both (a b c : Bool) :
    certified (bits c) 22 history (pair a b) (pair (a ^^ c) (b ^^ c)) := by
  unfold certified
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem apply (l : 2≤n) (d : drop x n=join (pair a b) (choose c s)) :
    drop (steps x 15) (n+22)=join (pair (a ^^ c) (b ^^ c)) s :=
  transfer (both a b c) l d

def seed (a b c : Bool) (s : Tape) :=
  Rec.concat (fun _=>false) 2 (join (pair a b) (choose c s))

theorem projection (a b c : Bool) (s : Tape) (j : Nat) :
    seed a b c s j=if j=2 then a else if j=6 then b
    else if j=12 ∨ j=14 ∨ j=16 ∨ j=19 ∨ j=23 then c
    else seed false false false s j := by
  by_cases h : j<33
  · have e : ∀a b c,∀i : Fin 33,
        seed a b c s i.val=if i.val=2 then a else if i.val=6 then b
        else if i.val=12 ∨ i.val=14 ∨ i.val=16 ∨ i.val=19 ∨ i.val=23 then c
        else seed false false false s i.val := by
      have d : ∀a b c,∀i : Fin 33,
          seed a b c (fun _=>false) i.val=if i.val=2 then a else if i.val=6 then b
          else if i.val=12 ∨ i.val=14 ∨ i.val=16 ∨ i.val=19 ∨ i.val=23 then c
          else seed false false false (fun _=>false) i.val := by decide +kernel
      have p (u v w : Bool) (i : Fin 33) :
          seed u v w s i.val=seed u v w (fun _=>false) i.val := by
        simp only [seed,join,choose,plate,Rec.concat,if_pos (show i.val-2-9<22 by omega)]
      intro u v w i
      rw [p,p]
      exact d _ _ _ _
    exact e a b c ⟨j,h⟩
  simp only [seed,join,choose,plate,Rec.concat,if_neg (show j≠2 by omega),
    if_neg (show j≠6 by omega),if_neg (show ¬(j=12 ∨ j=14 ∨ j=16 ∨ j=19 ∨ j=23) by omega),
    if_neg (show ¬j<2 by omega),if_neg (show ¬j-2<9 by omega),if_neg (show ¬j-2-9<22 by omega)]

theorem launch (a b c : Bool) (s : Tape) :
    drop (steps (seed a b c s) 15) 24=join (pair (a ^^ c) (b ^^ c)) s :=
  apply (n:=2) (by decide) (Rec.tail ..)

theorem tables (a b c : Bool) (s : Tape) (fs : List Control.Table) :
    let y := seed a b c (Control.load (Control.script fs) s)
    drop (steps y (15+2976*fs.length)) (24+4392*fs.length)=
      join (Control.apply fs (pair (a ^^ c) (b ^^ c))) s := by
  have e := Control.execute (by decide) (launch a b c (Control.load (Control.script fs) s))
  rw [Control.semantics,(Control.geometry fs).1,(Control.geometry fs).2,←steps_add] at e
  exact e

theorem running (a b c : Bool) (k : Nat) :
    drop (steps (seed a b c wall) (15+4*k)) (24+6*k)=
      join (pair (data (a ^^ c) (b ^^ c) k) (b ^^ c)) wall := by
  rw [steps_add]
  exact endless (by decide) (launch a b c wall) _

end Shade.Latch.Rotor.Odd
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
