import Rule30.TrackSpoolSpindlePortalShadeBinaryField

/-!
Use one field per data bit. The eastern selector chooses a count of
ones or of zeros. Every moving cut reacts to the actual count on the
same orbit, with no dependence of the common timing on a data value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v₀ : List Op} {a : Bool} {r : Nat}
namespace Field
open Race.Guard.Stable
variable {s : Tape} {w : List Bool} {b : Bool}

def tally (w : List Bool) (a : Bool) := w.count (!a)
def width (n r : Nat) := 112+713*n+rank r
def origin (n : Nat) := 64+495*n
def fixed (n : Nat) := 111+713*n
def dataRow (w : List Bool) (a : Bool) (r : Nat) := board (script w) a r
def output (w : List Bool) (a : Bool) (r t i : Nat) :=
  Rule30.run (dataRow w a r) (origin w.length+t) (↑(origin w.length+t:Nat)-↑(fixed w.length+i:Nat))

theorem run (w : List Bool) (a : Bool) (i : Nat) :
    Restart.Valid (script w) (i,a) ∧ Restart.finish (script w) (i,a)=(i+tally w a,a) ∧
    Restart.span (script w)=713*w.length ∧ Restart.age (script w)=495*w.length := by
  induction w generalizing i with
  | nil => simp [script,Restart.Valid,Restart.finish,Restart.age,Restart.span,tally]
  | cons b w ih =>
    obtain ⟨u,g,p,q⟩ := ih (i+(b != a).toNat)
    rw [script,List.map_cons,←show script w=w.map Op.add by rfl,Restart.Valid,
      Restart.finish,Restart.Op.eval,g,List.length_cons]
    refine ⟨⟨trivial,u⟩,?_,?_,?_⟩
    · cases a <;> cases b <;> simp [tally,List.count_cons] <;> omega
    · change 713+Restart.span _=_
      rw [p];omega
    change 495+Restart.age _=_
    rw [q];omega

theorem size_eq (w : List Bool) (r : Nat) :
    port (script w)=fixed w.length ∧ start (script w)=origin w.length ∧
    size (script w) r=width w.length r := by
  obtain ⟨_,_,p,q⟩ := run w false 0
  unfold size width start port Board.cut origin fixed Restart.delay
  omega

theorem input_eq (w : List Bool) (a : Bool) : Board.count (script w) a=tally w a := by
  rw [Board.count,(run w a 0).2.1,Nat.zero_add]

theorem probe_eq (w : List Bool) (a : Bool) (r t i : Nat) :
    output w a r t i=read (script w) a r t i := by
  obtain ⟨p,q,_⟩ := size_eq w r
  rw [read,site,p,q];rfl

theorem actual (h : 0<k) (l : k≤r) (u : 2^k*m≤tally w a) :
    let x := launch (script w) a r
    Future x (fixed w.length+rank k) (many (wall k) m) ∧
    output w a r (ticks k*m) (rank k)=odd m ∧
    output w a r (ticks k*m+offset k) (index k)=terminal k (tally w a) m := by
  have e := (run w a 0).1
  have p : 2^k*m≤Board.count (script w) a := by rwa [input_eq]
  obtain ⟨v,t,_⟩ := launches e l p
  have q := sees e h l p
  rw [(size_eq w r).1] at v
  rw [input_eq] at q
  rw [probe_eq,probe_eq]
  exact ⟨v,t,q⟩

theorem dataAt (w : List Bool) (a : Bool) (r j : Nat) (h : j<90+713*w.length+rank r) :
    dataRow w a r (-↑(22+j:Nat))=deck w (western w.length) j := by
  rw [dataRow,board,Cadence.tape,trim,if_pos (by rw [(size_eq w r).2.2]; unfold width;omega)]
  exact congrFun (layout w a) j

end Field
end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
