import Rule30.TrackSpoolSpindlePortalShadeLatchRotorStock

/-!
Clip the eight-state script to a finite initial row. Its two ends
are blank. A raw site depends on at most one data bit or the extra
Boolean. All nine rays of every intermediate frame are present on
this one orbit, including the first and the last frames.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor
namespace Crop
variable {s : Tape} {w : Nat} {z : List Bool} {b : Bool} {j k t : Nat}
open Grid.Revisit.ClockRail.Machine

def size (m w : Nat) := 290+713*m+w
def crop (z : List Bool) (b : Bool) (s : Tape) (w : Nat) : Tape :=
  fun j=>if j<size z.length w then seed z b s j else false
def board (z : List Bool) (b : Bool) (s : Tape) (w : Nat) := RingScan.row (crop z b s w)
def cell (z : List Bool) (b : Bool) (s : Tape) (w t j : Nat) :=
  Rule30.run (board z b s w) t (↑t-↑j)

theorem finite (z : List Bool) (b : Bool) (s : Tape) (w : Nat) (j : Int)
    (h : j≤ -↑(size z.length w) ∨ 0<j) : board z b s w j=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [crop,if_neg (by omega)]

theorem atRecord (z : List Bool) (b : Bool) (s : Tape) (w : Nat) (j k : Nat)
    (l : j<z.length) (r : k<713) :
    board z b s w (-↑(22+713*j+k:Nat))=Binary.Field.record z[j] k := by
  have e (w : List Bool) (s : Tape) (i : Nat) (h : i<w.length) :
      Binary.Field.deck w s (713*i+k)=Binary.Field.record w[i] k := by
    induction w generalizing i with
    | nil => simp at h
    | cons a w ih =>
      cases i with
      | zero => rw [Nat.mul_zero,Nat.zero_add,Binary.Field.deck,Rec.concat,if_pos r];rfl
      | succ i =>
        rw [Binary.Field.deck,Rec.concat,if_neg (by omega),Nat.mul_succ,
          show 713*i+713+k-713=713*i+k by omega,List.getElem_cons_succ]
        exact ih _ _
  have p : size z.length w=290+713*z.length+w := rfl
  rw [board,Cadence.tape,crop,if_pos (by omega),Nat.add_assoc]
  exact (congrFun (layout z b s) (713*j+k)).trans (e ..)

theorem control (z : List Bool) (b : Bool) (s : Tape) (w : Nat) (k : Nat)
    (l : k<268+w) :
    board z b s w (-↑(base z.length+k:Nat))=equip z.length b s k := by
  have e (w : List Bool) (s : Tape) : Binary.Field.deck w s (713*w.length+k)=s k := by
    induction w with
    | nil => simp [Binary.Field.deck]
    | cons a w ih =>
      rw [List.length_cons,Binary.Field.deck,Rec.concat,if_neg (by omega),Nat.mul_succ,
        show 713*w.length+713+k-713=713*w.length+k by omega]
      exact ih
  have p : size z.length w=290+713*z.length+w := rfl
  rw [board,Cadence.tape,crop,base,if_pos (by omega),Nat.add_assoc]
  exact (congrFun (layout z b s) (713*z.length+k)).trans (e ..)

/-- This selector reads one bit. Off the record interval the only
possible input to the fixed hardware is the final flag. -/
def operand (z : List Bool) (b : Bool) (j : Nat) : Bool :=
  if h : (j-22)/713<z.length then z[(j-22)/713] else b

def tile (m : Nat) (s : Tape) (w : Nat) (j : Nat) (a : Bool) : Bool :=
  if j<22 then
    if j<3 then false else Renew.Op.keep.word.testBit (j-3)
  else if j<base m then Binary.Field.record a ((j-22)%713)
  else if j<size m w then equip m a s (j-base m)
  else false

theorem projection (z : List Bool) (b : Bool) (s : Tape) (w : Nat) (j : Nat) :
    board z b s w (-↑j)=tile z.length s w j (operand z b j) := by
  have p : size z.length w=290+713*z.length+w := rfl
  rw [tile]
  by_cases e : j<22
  · rw [if_pos e,board,Cadence.tape,crop,if_pos (by omega),seed,Renew.adapter,
      Rec.concat]
    split
    · rfl
    rw [Rec.concat,if_pos (by omega)]
  rw [if_neg e]
  by_cases h : j<base z.length
  · have l : (j-22)/713<z.length := by unfold base at h;omega
    have d := atRecord z b s w ((j-22)/713) ((j-22)%713) l (by omega)
    rw [show 22+713*((j-22)/713)+(j-22)%713=j by omega] at d
    rw [if_pos h,operand,dif_pos l]
    exact d
  have u : ¬ (j-22)/713<z.length := by unfold base at h;omega
  rw [if_neg h,operand,dif_neg u]
  split
  · have r := control z b s w (j-base z.length) (by unfold base;omega)
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at r
  exact finite _ _ _ _ _ (by omega)

theorem same (z : List Bool) (b : Bool) (s : Tape) (w : Nat) :
    ∀j<size z.length w,crop z b s w j=seed z b s j :=
  fun _ h=>if_pos h

theorem clip (l : j<size z.length w) :
    cell z b s w t j=steps (seed z b s) t j := by
  have h := through (same z b s w) t _ l
  conv at h => lhs; rw [←run_eq,atTime,Cascade.frame,Int.zero_add]
  exact h

end Crop

def board (z : List Bool) (b : Bool) (g : List Op) :=
  Crop.board z b (program g (fun _=>false)) (width g)

theorem projection (z : List Bool) (b : Bool) (g : List Op) (j : Nat) :
    board z b g (-↑j)=Crop.tile z.length (program g (fun _=>false)) (width g)
      j (Crop.operand z b j) := Crop.projection ..

theorem geometry (m : Nat) (g : List Op) :
    Crop.size m (width g)≤290+713*m+60*g.length ∧ date m g≤203+495*m+41*g.length := by
  have h := sizeBound g
  unfold Crop.size date age
  omega

theorem actual (z : List Bool) (b : Bool) (g u : List Op) (j : Nat) (l : j<9) :
    let t := date z.length g
    let n := site z.length g
    Rule30.run (board z b (g++u)) t (↑t-↑(n+j:Nat))=
      (word (reached z b g)).testBit j := by
  have a := (splitCode g u (fun _=>false)).2.1
  have p : site z.length g+j<Crop.size z.length (width (g++u)) := by
    unfold site base Crop.size
    omega
  exact (Crop.clip (z:=z) (b:=b) (s:=program (g++u) (fun _=>false))
    (t:=date z.length g) p).trans ((Stage.unpack (visit z b g u)).1 j l)

end Shade.Latch.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
