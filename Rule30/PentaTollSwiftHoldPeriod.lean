import Rule30.PentaTollSwiftHoldWatch
import Rule30.PentaTollEyeInput

/-! A periodic program aligned to triples gives one finite installation, with the
packet at zero and arbitrary finite eastern input at eight. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)
set_option Elab.async false
variable {p : Program} {r : Nat}

def Repeats (p : Program) (r : Nat) := 0<r ∧ r%3=0 ∧ ∀i,p (i+r)=p i
def code (p : Program) (r : Nat) :=
  Diagonal.Packets.Spatial.encode (row p) (139074*r) (278148*r) 8 (fun _ => row p)
def input (p : Program) (r : Nat) (east : Period) := Eye.appendInput (code p r) east

theorem Repeats.load (h : Repeats p r) (i : Nat) (x : Row) :
    Hold.load p (i+r) x=Hold.load p i x := by
  have a := h.2.1
  have e : dest p (i+r)=dest p i := by
    funext q
    simp only [dest,face,fresh,h.2.2,show i+r+1=i+1+r by omega,
      show (i+1+r)%3=(i+1)%3 by omega]
  simp only [Hold.load,lead,mid,last,e,h.2.2,fresh,show (i+r)%3=i%3 by omega,
    show (i+r+1)%3=(i+1)%3 by omega]

theorem Repeats.same (h : Repeats p r) : supply p r=supply p 0 := by
  have e (k i : Nat) : build p (i+r) k=build p i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.load,show i+r+1=i+1+r by omega,ih]
  funext j
  have u := e ((-j).toNat/139074+1) 0
  rw [Nat.zero_add] at u
  rw [supply,supply,u]

theorem Repeats.returned (h : Repeats p r)
    (j : Int) (l : j≤ -1-↑(139074*r:Nat)) :
    right (row p) (139074*r) j=right (row p) 0 (j+↑(139074*r:Nat)) := by
  let i := j+↑(139074*r:Nat)
  have f : Fits (row p) p := seed _
  have a := (f.live r).base i (by unfold i;omega)
  have b := (seed p).base i (by unfold i;omega)
  rw [h.same] at a
  rw [right,right,Int.ofNat_zero,Int.add_zero]
  exact a.trans b.symm

theorem Repeats.built (h : Repeats p r) : (code p r).row []=row p := by
  have d : Determined (row p) (-1-↑(139074*r:Nat)) (278148*r) := by
    have q := h.1
    rw [show 278148*r=2*(139074*r) by omega]
    exact determines (d:=139074*r) (s:=0) (by omega) (by omega) h.returned
  apply d.encoded (m:=8) (f:=fun _ => row p)
  · exact fun _ _ => rfl
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega)]

theorem edge (p : Program) (r : Nat) : (code p r).start []+↑((code p r).data []).length=8 := by
  simp only [code,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

theorem Repeats.ready (h : Repeats p r) (east : Period) (w : List Bool) :
    Fits ((input p r east).row w) p := by
  have g (i : Int) (a : i<8) : (input p r east).row w i=row p i :=
    (Eye.appendInput_left (code p r) east w i (by rw [edge];exact a)).trans (congrFun h.built i)
  constructor
  · intro i l
    rw [g _ (by omega)]
    exact (seed p).base i l
  intro i l
  rw [g _ (by omega)]
  exact (show Ready (row p) p 0 (false,false) from seed p).data i l

theorem eastBit (p : Program) (r : Nat) (east : Period) (w : List Bool) (j : Nat) :
    (input p r east).row w (8+↑j)=if a : j<w.length then w[j] else east.read (j-w.length) := by
  have h := Eye.appendInput_right (code p r) east w j
  rw [edge] at h
  exact h

theorem budget (p : Program) (r : Nat) (east : Period) (w : List Bool) :
    let b := input p r east
    (b.data w).length+b.left.bits.length≤139074*r+8+2^(278148*r)+w.length := by
  have z : ((code p r).data []).length+(code p r).left.bits.length≤139074*r+8+2^(278148*r) :=
    Diagonal.Packets.Spatial.budget _ _ _ _ _ _
  simp only [input,Eye.appendInput,List.length_append]
  omega

end Rule30.Penta.Toll.Swift.Hold
