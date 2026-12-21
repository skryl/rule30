import Rule30.TrackSpoolSpindlePortalShadeLatchRotorCompile
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorOrbit

/-!
A finite patch with arbitrary, fixed eight-state transition tables.
The same input rule applies for every table sequence. One cell of
the patch uses at most one bit of the arithmetic input or the flag.
The tables themselves are compiled ahead of time. No value reached
by the register is used to choose the initial commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Control
variable {x s : Tape} {n : Nat} {q : Index}
abbrev Table := Index → Index

theorem anyMap (f : Table) (l : 2≤n) (d : drop x n=join q (load (compile f) s)) :
    drop (steps x 2976) (n+4392)=join (f q) s := by
  have e := execute (g:=compile f) l d
  rwa [(size f).1,(size f).2,correct] at e

def script (fs : List Table) := fs.flatMap compile
def apply : List Table → Index → Index
  | [],i => i
  | f::fs,i => apply fs (f i)

theorem semantics (fs : List Table) (i : Index) : run (script fs) i=apply fs i := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
    rw [script,List.flatMap_cons,run_append,correct,apply]
    exact ih _

theorem geometry (fs : List Table) :
    width (script fs)=4392*fs.length ∧ ticks (script fs)=2976*fs.length := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    have p := size_append (compile f) (script fs)
    have a := size f
    rw [show script (f::fs)=compile f++script fs by rfl,List.length_cons]
    omega

def point (z : List Bool) (b : Bool) (fs : List Table) :=
  apply fs (encode (state z) b)
def time (m k : Nat) := 203+495*m+2976*k
def ray (m k : Nat) := 281+713*m+4392*k
def span (m k : Nat) := 290+713*m+4392*k

theorem arrive (z : List Bool) (b : Bool) (fs us : List Table) (s : Tape) :
    drop (steps (seed z b (load (script (fs++us)) s)) (time z.length fs.length))
      (ray z.length fs.length)=join (point z b fs) (load (script us) s) := by
  have e := visit z b (script fs) (script us) s
  rw [←show script (fs++us)=script fs++script us by rw [script,List.flatMap_append];rfl,
    semantics,(geometry fs).1,(geometry fs).2] at e
  have t : date z.length []=203+495*z.length := by
    unfold date age
    change 4+495*z.length+199+0=203+495*z.length
    omega
  have d : site z.length []=281+713*z.length := by
    unfold site base
    change 22+713*z.length+259+0=281+713*z.length
    omega
  rw [t,d] at e
  exact e

def supply (fs : List Table) := load (script fs) (fun _=>false)
def board (z : List Bool) (b : Bool) (fs : List Table) :=
  Crop.board z b (supply fs) (4392*fs.length)

theorem finite (z : List Bool) (b : Bool) (fs : List Table) (j : Int)
    (h : j≤ -↑(span z.length fs.length) ∨ 0<j) : board z b fs j=false :=
  Crop.finite z b (supply fs) (4392*fs.length) j h

theorem projection (z : List Bool) (b : Bool) (fs : List Table) (j : Nat) :
    board z b fs (-↑j)=Crop.tile z.length (supply fs) (4392*fs.length)
      j (Crop.operand z b j) := Crop.projection ..

theorem actual (z : List Bool) (b : Bool) (fs us : List Table) (j : Nat) (l : j<9) :
    let t := time z.length fs.length
    let n := ray z.length fs.length
    Rule30.run (board z b (fs++us)) t (↑t-↑(n+j:Nat))=
      (word (point z b fs)).testBit j := by
  have p : ray z.length fs.length+j<Crop.size z.length (4392*(fs++us).length) := by
    rw [List.length_append]
    unfold ray Crop.size
    omega
  exact (Crop.clip (z:=z) (b:=b) (s:=supply (fs++us)) (t:=time z.length fs.length)
    p).trans ((Stage.unpack (arrive z b fs us (fun _=>false))).1 j l)

end Shade.Latch.Rotor.Control
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
