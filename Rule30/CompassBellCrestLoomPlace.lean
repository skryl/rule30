import Rule30.CompassBellCrestLoomCost

/-!
The slot for pair i, place j depends only on those indices and
the public dimensions h and n. All slots are installed whether
or not an earlier comparison will report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open HiddenTile

def position : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | h+1,_,_,i,0 => stride (h+1)*i+depth (h+1)
  | h+1,n,m,i,j+1 => stride (h+1)*n+m+position h n (2*m) i j

def slot (h n i j : Nat) := h+position h n 1 i j
def probe (p : Nat×Nat) (j : Nat) := (p.1.testBit j,p.2.testBit j)

theorem positionLower {h j : Nat} (e : j<h) (n m i : Nat) (l : 0<m) :
    j<position h n m i j := by
  induction h generalizing m j with
  | zero => omega
  | succ h ih =>
    cases j
    · rw [position];have := depthPos (h+1);omega
    case succ j =>
      have z := ih (j:=j) (by omega) (2*m) (by omega)
      rw [position];omega

theorem batchAppend (h : Nat) (p : Nat×Nat) (u v : Data) :
    batch h (u++p::v)=batch h u++(cell h (digit p)++batch h v) := by
  rw [batch,List.flatMap_append,List.flatMap_cons];rfl

theorem atPosition {h j : Nat} (l : j<h) (m : Nat) (u v : Data) (p : Nat×Nat) :
    ∃a b, trace h (u++p::v) m=a++probe p j::b ∧
      a.length=position h (u++p::v).length m u.length j := by
  induction h generalizing m j u v p with
  | zero => omega
  | succ h ih =>
    cases j
    · rw [trace,batchAppend,cell]
      refine ⟨batch (h+1) u++wait (depth (h+1)),wait (depth (h+1)+1)++batch (h+1) v++
        wait m++trace h (down (u++p::v)) (2*m),?_,?_⟩
      · simp only [List.append_assoc,List.cons_append,probe,digit,high,Nat.testBit_zero]
      rw [List.length_append,batchSize,wait,List.length_replicate,position]
    case succ j =>
      obtain ⟨a,b,e,q⟩ := ih (j:=j) (by omega) (2*m) (down u) (down v) (half p)
      rw [trace,show down (u++p::v)=down u++half p::down v by
        simp only [down,List.map_append,List.map_cons],e]
      refine ⟨batch (h+1) (u++p::v)++wait m++a,b,?_,?_⟩
      · simp only [List.append_assoc,probe,half,Nat.testBit_succ]
      rw [List.length_append,List.length_append,batchSize,wait,List.length_replicate,q,position]
      simp only [List.length_append,List.length_cons,down,List.length_map]

theorem atSlot {h j : Nat} (l : j<h) (u v : Data) (p : Nat×Nat) :
    ∃a b, script (seed h (u++p::v))=a++probe p j::b ∧
      a.length=slot h (u++p::v).length u.length j := by
  obtain ⟨a,b,e,q⟩ := atPosition l 1 u v p
  rw [layout h (by simp),plan,e]
  exact ⟨wait h++a,b,by rw [List.append_assoc],by
    rw [List.length_append,wait,List.length_replicate,q,slot]⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
