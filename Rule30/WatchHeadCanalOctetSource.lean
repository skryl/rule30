import Rule30.WatchHeadCanalOctetDense

/-! A first raw pass generates U^(n+1) D U^n E. One missing U at
any of n unknown positions instead produces equal arms with unlimited
further writes. The two allowed deletions differ at a neutral bit. -/
namespace Rule30.SparseTag.Octet
open Tide.Duplex.Challenge (batch long plus)
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

def size (n : Nat) := 14*(2*n+3)
def depth (w : Bits) := w.length/28-1
def tail (n : Nat) := frame (some false)++(batch n++frame none)
def hole (z : Bool) : Bits :=
  [false,false,false,false,false,false,z,false,false,false,false,false,false,false]
def intact (n : Nat) := Depth.raw (n+1) n false
def defect (n i : Nat) (z : Bool) := batch i++(hole z++(batch (n-i)++tail n))
def promised (n : Nat) (w : Bits) := w=intact n ∨ ∃i<n,∃z,w=defect n i z

variable (n i : Nat) (z : Bool)

theorem complete : intact n=batch (n+1)++tail n :=
  Tide.Duplex.Challenge.first _ _

theorem recovery {w : Bits} (l : w.length=size n) : depth w=n := by
  unfold depth;rw [l];unfold size;omega

theorem length : (intact n).length=size n := by
  rw [intact,Depth.length,Depth.size,size];omega

theorem width (h : i≤n) : (defect n i z).length=size n := by
  simp only [defect,tail,List.length_append,long,show (hole z).length=14 from rfl,
    show (frame (some false)).length=14 from rfl,show (frame none).length=14 from rfl,size]
  omega

theorem formed {w : Bits} (p : promised n w) : w.length=size n := by
  rcases p with rfl|⟨i,h,z,rfl⟩
  · exact length n
  exact width n i z (Nat.le_of_lt h)

theorem structureAt (h : i≤n) :
    intact n=batch i++(frame (some true)++(batch (n-i)++tail n)) := by
  rw [complete,show batch (n+1)=batch i++(batch 1++batch (n-i)) by
    rw [←Tide.Duplex.Challenge.plus,←Tide.Duplex.Challenge.plus];congr 1;omega,List.append_assoc,List.append_assoc]
  rfl

theorem neutral : Sweep 0 (hole z) 0 [] False := by
  cases z <;> exact (pass 0 (hole _)).iff (by decide +kernel)

theorem cancellation (h : i≤n) :
    Sweep 0 (defect n i z) 0 (stream (Depth.line n n false)) False := by
  have t : Sweep 0 (tail n) 0 (stream ([some false]++Depth.arm n true)) False := by
    have u := load ([some false]++Depth.arm n true)
    simp only [inputs,Depth.arm,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at u
    exact u
  have q := (load (Depth.group i)).join ((neutral z).join ((load (Depth.group (n-i))).join t))
  simpa only [List.nil_append,←stream_append,←List.append_assoc,
    ←Depth.add,Nat.add_sub_of_le h,defect,batch,Depth.line,Depth.arm,
    show Duel.tag false=some false from rfl] using q.iff
      (show (False ∨ False ∨ False ∨ False) ↔ False by simp)

theorem never (h : i≤n) : ¬Reaches (CTS.initial program (defect n i z)) := by
  have e : ¬Reaches (CTS.initial program (Depth.raw n n false)) := by
    rw [Depth.source];simp
  change ¬Reaches (atPhase 0 (inputs (Depth.line n n false))) at e
  rw [(load _).whole] at e
  change ¬Reaches (atPhase 0 (defect n i z))
  rwa [(cancellation n i z h).whole]

theorem live (h : i≤n) (j : Nat) :
    ¬CTS.halted (state program (defect n i z) j) := by
  have g := Walk.pass (cancellation n i z h)
  rw [width n i z h] at g
  by_cases a : j<size n
  · apply g.live _ _ a
    change stream (Depth.line n n false)≠[]
    intro e
    have p := lineSize (Depth.line n n false)
    rw [e,List.length_nil,Depth.line,Depth.arm,Depth.arm] at p
    simp only [List.length_append,List.length_cons,List.length_nil,Depth.count] at p
    omega
  rw [state,show j=size n+(j-size n) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (At (atPhase 0 (defect n i z)) (size n)) _)
  rw [g.1]
  have d := Depth.perpetual n (Depth.size n n+(j-size n))
  rw [state,Focus.Path.plus] at d
  change ¬CTS.halted (At (At (CTS.initial program (Depth.raw n n false)) (Depth.size n n)) _) at d
  rw [(Depth.initial n false).1] at d
  exact d

end Rule30.SparseTag.Octet
