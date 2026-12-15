import Rule30.CompassBellApertureSevenSoundSlots

/-! The timing projection overwrites two fixed intervals of
the raw input. Their boundaries depend only on length. The
projection never looks for a missing block. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open SparseTag
open SparseTag.Strike (U D)

def level (v : Bits) := (v.length/28-1)/4-1

def projectAt (m : Nat) (v : Bits) :=
  let start := v.take (14*m)
  let core := (v.drop (14*m)).drop (28*m)
  let mid := core.take (14*(2*m+1))
  let tail := (core.drop (14*(2*m+1))).drop (28*m)
  start++runOf (2*m) true++mid++runOf (2*m) false++tail

def project (v : Bits) := projectAt (level v+1) v

theorem addRun (i j : Nat) (b : Bool) : runOf i b++runOf j b=runOf (i+j) b := by
  rw [runOf,runOf,runOf,←join]
  simp

theorem span (m : Nat) (b : Bool) : (runOf m b).length=14*m := by
  rw [runOf,width,List.length_replicate]

theorem projected (m : Nat) (a x c y e : Bits)
    (u : a.length=14*m) (v : x.length=28*m)
    (w : c.length=14*(2*m+1)) (z : y.length=28*m) :
    projectAt m (a++x++c++y++e)=a++runOf (2*m) true++c++runOf (2*m) false++e := by
  simp only [projectAt,List.append_assoc,←u,←v,←w,List.take_left,List.drop_left]
  rw [v,←z,List.drop_left]

namespace Data
variable (a : Data) (p : Nat) (b : Bool)

def stem := slots a.left
def center := slots a.right++SparseTag.frame D++slots (negate a.left)
def finish := slots (negate a.right)++SparseTag.frame none
def activeBand := slots (a.block p b)
def otherBand := slots (negate (a.block p b))
def filled := a.stem++runOf (2*a.m) true++a.center++runOf (2*a.m) false++a.finish

theorem bands : a.raw p b=a.stem++a.activeBand p b++a.center++a.otherBand p b++a.finish := by
  simp only [raw,input,bits,stem,activeBand,center,negate,otherBand,finish,
    List.map_append,join,List.append_assoc]

theorem middle : a.center.length=14*(2*a.m+1) := by
  simp only [center,List.length_append,negate,width,List.length_map,
    show (SparseTag.frame D).length=14 from rfl,a.lw,a.rw]
  unfold m;omega

theorem parts :
    a.activeBand p b=runOf p true++runOf a.m b++runOf (a.m-p) true ∧
    a.otherBand p b=runOf p false++runOf a.m (!b)++runOf (a.m-p) false := by
  simp [activeBand,otherBand,block,negate,join,List.map_append,List.map_replicate,runOf]

theorem readLevel (l : p≤a.m) : level (a.raw p b)=a.n := by
  rw [level,a.full p b l,size,m]
  omega

theorem read (l : p≤a.m) : project (a.raw p b)=a.filled := by
  rw [project,a.readLevel p b l,a.bands]
  apply projected
  · rw [stem,width,a.lw]
  · rw [(a.parts p b).1,List.length_append,List.length_append,span,span,span]
    unfold m at *;omega
  · exact a.middle
  rw [(a.parts p b).2,List.length_append,List.length_append,span,span,span]
  unfold m at *;omega

theorem constant (l : p≤a.m) : a.raw p true=a.filled := by
  rw [a.bands,(a.parts p true).1,(a.parts p true).2,show (!true)=false from rfl,
    addRun,addRun,addRun,addRun,show p+a.m+(a.m-p)=2*a.m by omega]
  rfl

theorem filledLength : a.filled.length=a.size := by
  rw [←a.constant 0 (Nat.zero_le _),a.full 0 true (Nat.zero_le _)]

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
