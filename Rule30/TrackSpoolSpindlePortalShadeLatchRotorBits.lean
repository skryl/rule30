import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMachine

/-!
A positive loader for the entire eight-state register. In increasing
ray order the 21 initial cells are 1zxzzxxyy1xx001000100. The
outgoing trace is the same for all eight assignments. One advance
places the three independent inputs in ordinary binary order.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 5100
set_option maxHeartbeats 4200000

namespace Shade.Latch.Rotor.Bits
variable {x y z : Bool} {s w : Tape} {n : Nat}

def binary (x y z : Bool) : Index :=
  ⟨x.toNat+2*y.toNat+4*z.toNat,by cases x <;> cases y <;> cases z <;> decide⟩
def key (x y z : Bool) := 279041+3172*x.toNat+384*y.toNat+26*z.toNat
def outgoing := digits "020122"
def first (x y z : Bool) := binary x y z+7
def feed (x y z : Bool) (s : Tape) := plate (key x y z) 21 outgoing s
def install (x y z : Bool) (s : Tape) := feed x y z (Op.advance.load s)

theorem check (x y z : Bool) :
    free 19 (Range.pack (key x y z) 19) outgoing=true ∧
    read (band (Range.pack (key x y z) 19) 6) 12 9 (word (first x y z))=true := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem projection (x y z : Bool) (s : Tape) (j : Nat) :
    install x y z s j=
      if j=2 ∨ j=5 ∨ j=6 ∨ j=10 ∨ j=11 then x
      else if j=7 ∨ j=8 then y
      else if j=1 ∨ j=3 ∨ j=4 then z
      else install false false false s j := by
  by_cases p : j<21
  · rw [install,feed,plate,Rec.concat,if_pos p,install,feed,plate,Rec.concat,if_pos p]
    have h : ∀a b c : Bool, ∀i : Fin 21,
        (key a b c).testBit i.val=
        if i.val=2 ∨ i.val=5 ∨ i.val=6 ∨ i.val=10 ∨ i.val=11 then a
        else if i.val=7 ∨ i.val=8 then b
        else if i.val=1 ∨ i.val=3 ∨ i.val=4 then c
        else (key false false false).testBit i.val := by decide +kernel
    exact h x y z ⟨j,p⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    install,feed,plate,Rec.concat,if_neg p,install,feed,plate,Rec.concat,if_neg p]

theorem enter (l : 2≤n) (d : drop w n=feed x y z s) :
    drop (steps w 6) (n+12)=join (first x y z) s := by
  obtain ⟨u,e⟩ := Stage.unpack d
  have g := check x y z
  apply together
  · exact see (v:=[]) (t:=6) (l:=19) l u rfl (by rw [survey];exact g.2) (by omega)
  have p : Future w (n+21) outgoing := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm 2 n] at u ⊢
    exact free_ok (Range.inside u) g.1
  have t : trace (steps w 6) (n+21) 6=outgoing.reverse := p
  rw [show n+12+9=n+21 by omega,Repeat.before,t,e,Repeat.packed]

theorem launch (l : 2≤n) (d : drop w n=install x y z s) :
    drop (steps w 8) (n+15)=join (binary x y z) s := by
  have e := Op.go (c:=.advance) (by omega) (enter l d)
  have h : Op.advance.apply (first x y z)=binary x y z := by
    cases x <;> cases y <;> cases z <;> rfl
  rw [h,←steps_add] at e
  exact e

theorem tables (fs : List Control.Table) (l : 2≤n)
    (d : drop w n=install x y z (Control.load (Control.script fs) s)) :
    drop (steps w (8+2976*fs.length)) (n+15+4392*fs.length)=
      join (Control.apply fs (binary x y z)) s := by
  have e := Control.execute (by omega) (launch l d)
  rw [Control.semantics,(Control.geometry fs).1,(Control.geometry fs).2,←steps_add] at e
  exact e

end Shade.Latch.Rotor.Bits
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
