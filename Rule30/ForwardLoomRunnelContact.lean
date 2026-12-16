import Rule30.ForwardLoomRunnelAlarm

/-! Each pair has two physical input intervals. At the end of
the first, site 7 is the generated left residue. Site 6 stores
it until the right interval begins. At the end of the second,
site 7 is the right residue and site 6 is their equality bit. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase data)
open HiddenTile.Holly.Home.Nine (shows observed)
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo.Depth (tree)
open Plait (period6 intact start)

def base (x : Row) (d k : Nat) := run x (period6*(span d*k))
def endRow (x : Row) (d : Nat) := run x (period6*width d)
def following (x : Row) (d : Nat) := run x (period6*(width d+1))
def right (x : Row) (d k : Nat) := following (base x d k) d
def Held (x : Row) (d : Nat) (b : Bool) (i : Phase) :=
  ∃w,Ready x (panel d (piece d b)++w) i

variable {d i j k n : Nat} {x : Row} {b : Bool} {p : Phase}

theorem afterBlock (d : Nat) (a b : Word) (l : k<n) :
    ∃w,program d a b n=scan d a b k++(block d a b k++w) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤n by omega)
  clear l
  have h (t : Nat) : ∃v,scan d a b (k+1+t)=scan d a b (k+1)++v := by
    induction t with
    | zero => exact ⟨[],by simp⟩
    | succ t ih =>
      obtain ⟨w,e⟩ := ih
      rw [Nat.add_succ,scan,e,List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := h r
  exact ⟨v++[.release],by rw [program,e,scan,List.append_assoc,List.append_assoc]⟩

theorem Loaded.groups (g : Loaded x d i j n) (l : k<n) (h : intact (i+1) (j+1) k=true) :
    ∃v,Ready (base x d k)
      (panel d (piece d (Plait.label (i+1) k))++
        (.store::(panel d (piece d (Plait.label (j+1) k))++(.judge::v)))) 3 := by
  obtain ⟨w,e⟩ := afterBlock d (tree (i+d)) (tree (j+d)) l
  rw [Loaded,track,e] at g
  have r := g.after
  rw [time,sizeScan,current,h,block,stationAt,stationAt,indexed,indexed] at r
  refine ⟨w,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using r

theorem lengthPanel (d : Nat) (b : Bool) : (panel d (piece d b)).length=width d := by
  rw [panel,List.length_append,symbols,List.length_map,List.length_replicate]
  have := sizePiece d b
  omega

theorem Loaded.left (g : Loaded x d i j n) (l : k<n) (h : intact (i+1) (j+1) k=true) :
    Held (base x d k) d (Plait.label (i+1) k) 3 := by
  obtain ⟨w,e⟩ := g.groups l h
  exact ⟨_,e⟩

theorem Loaded.right (g : Loaded x d i j n) (l : k<n) (h : intact (i+1) (j+1) k=true) :
    Held (Runnel.right x d k) d (Plait.label (j+1) k) (saved (Plait.label (i+1) k)) := by
  obtain ⟨w,e⟩ := g.groups l h
  have u := e.after.next
  rw [time,lengthPanel,action,letter,store,←run_add,←Nat.mul_succ] at u
  exact ⟨_,u⟩

theorem Held.endPhase (g : Held x d b p) :
    ∃v,Ready (endRow x d) v (move (digit b) p) := by
  obtain ⟨w,r⟩ := g
  have u := r.after
  rw [time,lengthPanel,action,letter] at u
  exact ⟨_,u⟩

theorem Loaded.reads (g : Loaded x d i j n) (l : k<n) (h : intact (i+1) (j+1) k=true) :
    let a := Plait.label (i+1) k
    let b := Plait.label (j+1) k
    let y := Runnel.right x d k
    endRow (base x d k) d 7=a ∧ y 6=a ∧ endRow y d 7=b ∧ endRow y d 6=(a==b) := by
  obtain ⟨v,u⟩ := (g.left l h).endPhase
  have z := g.right l h
  obtain ⟨w,p⟩ := z.endPhase
  obtain ⟨r,q⟩ := z
  dsimp only
  rw [show endRow (base x d k) d 7=_ from u.sample 7 (by decide),
      show Runnel.right x d k 6=_ from q.sample 6 (by decide),
      show endRow (Runnel.right x d k) d 7=_ from p.sample 7 (by decide),
      show endRow (Runnel.right x d k) d 6=_ from p.sample 6 (by decide)]
  cases Plait.label (i+1) k <;> cases Plait.label (j+1) k <;> decide

theorem Loaded.judged (g : Loaded x d i j n) (l : k<n) (h : intact (i+1) (j+1) k=true) :
    let y := endRow (Runnel.right x d k) d
    y 6=true ↔ intact (i+1) (j+1) (k+1)=true := by
  dsimp only
  rw [(g.reads l h).2.2.2,intact,h,Bool.true_and]

end Rule30.ForwardLoom.Runnel
