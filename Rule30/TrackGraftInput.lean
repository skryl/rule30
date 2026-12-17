import Rule30.TrackGraftCost

/-! The literal input is present before the first tick. This scan
reads sixteen different cells per pair with no decoding of symbols,
including six distinct zeros at the end of each letter. -/
namespace Rule30.TrackGraft
open DoubleRelay.Bobbin
open TrackBrake (fuse)
set_option Elab.async false

def firstPins : List Pin :=
  [(0,0),(1,0),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),
   (2,0),(3,0),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11)]

def entry (x : Row) (d i : Nat) := firstPins.map (sample x d 0 i)
def readInput (x : Row) (d n : Nat) := fuse (entry x d) n

theorem entry_disjoint : firstPins.Nodup ∧ firstPins.length=16 ∧
    firstPins.all (fun p => decide (p.1<5 ∧ p.2<139))=true := by decide +kernel

variable {d i : Nat} {w : Data} {p : Pair}

theorem incoming (e : w[i]?=some p) (d : Nat) :
    entry (load d w) d i=Weave.input [p.1,p.2] := by
  have a := inlet d e
  simp only [Prod.mk.injEq] at a
  have z (n : Nat) (r : n<139) : sample (load d w) d 0 i (4,n)=false :=
    (locations d e).2.2.2.2.bare 0 n (by omega) r
  have b (r : Nat) : sample (load d w) d 0 i (r,0)=load d w (place d i r) := by
    simp [sample,spot,run]
  have h (u v : Bool) :
      [!u,u,false,false,false,false,false,false,!v,v,false,false,false,false,false,false]=
      Weave.input [u,v] := by cases u <;> cases v <;> rfl
  simp only [entry,firstPins,List.map_cons,List.map_nil]
  rw [b 0,b 1,b 2,b 3,a.1,a.2.1,a.2.2.1,a.2.2.2]
  simp only [z 0 (by decide),z 1 (by decide),z 2 (by decide),z 3 (by decide),z 4 (by decide),
    z 5 (by decide),z 6 (by decide),z 7 (by decide),z 8 (by decide),z 9 (by decide),
    z 10 (by decide),z 11 (by decide),h]

theorem raw_start (w : Data) (d : Nat) : readInput (load d w) d w.length=(input w).tape := by
  have a (n : Nat) (l : n≤w.length) :
      readInput (load d w) d n=Weave.input (unpack (w.take n)) := by
    induction n with
    | zero => rfl
    | succ i ih =>
      have q := List.getElem?_eq_getElem (show i<w.length by omega)
      rw [readInput,fuse,←readInput,ih (by omega),incoming q,List.take_add_one,q]
      simp only [Weave.input,unpack,Option.toList_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [a w.length (Nat.le_refl _),List.take_length];rfl

theorem Group.raw (g : Group d) :
    readInput (relative (install.row (unpack g.pairs)) d) (d+1) g.pairs.length=
    (input g.pairs).tape := by
  have h (i : Nat) : sample (relative (mount d g.pairs) d) (d+1) 0 i=
      sample (load (d+1) g.pairs) (d+1) 0 i := by
    funext r
    apply preserved (by omega)
    unfold place endTime;omega
  rw [material,←raw_start _ (d+1)]
  have a : entry (relative (mount d g.pairs) d) (d+1)=entry (load (d+1) g.pairs) (d+1) := by
    funext i;rw [entry,entry,h]
  rw [readInput,readInput,a]

end Rule30.TrackGraft
