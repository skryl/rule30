import Rule30.WatchHeadRomSeparate

/-!
No program argument is supplied to a command. Its only inputs
are the current row and a proposed elapsed number of strobes.
Counts, their extent, the marked line and the selected appendant
are all on the physical moving row at launch.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadPilot (q)

def Event (x : Row) (t : Nat) : Prop :=
  ∃ j,j≤t ∧ ∃ a,a≤t ∧ Pop x j a ∧
    ∃ n,n≤t ∧ End x n ∧ Write (q.after x a) (load x n) (t-a)

def elapsed (r : Source) (j : Nat) (b : Bool) (w : Word) :=
  cost j b w+duration (j+1) w (emit r j (b::w))

theorem progress {x : Row} {t : Nat} (e : Event x t) : 0<t ∧ x 12=false := by
  obtain ⟨_,_,a,l,p,_⟩ := e
  exact ⟨Nat.lt_of_lt_of_le p.2.2.1 l,p.1⟩

theorem issued (r : Source) (m j : Nat) (b : Bool) (w : Word) (t : Nat) :
    Event (state r m j (b::w)) t ↔ t=elapsed r j b w := by
  constructor
  · rintro ⟨i,_,a,l,p,n,_,h,g⟩
    obtain ⟨u,v⟩ := samePop p (pop (program r m) j b w)
    subst i a
    obtain rfl := lengthUnique h (size r m j (b::w))
    rw [command,state,afterPop,timed] at g
    rw [elapsed];omega
  rintro rfl
  have a := (delay j b w).1
  have z := sizeBound (j+1) w (emit r j (b::w))
  rw [elapsed]
  refine ⟨j,by omega,cost j b w,by omega,pop (program r m) j b w,
    span (emit r j (b::w)),by omega,size ..,?_⟩
  rw [command,state,afterPop,timed,Nat.add_sub_cancel_left]

theorem transition (r : Source) (m j : Nat) (b : Bool) (w : Word) :
    q.after (state r m j (b::w)) (elapsed r j b w)=
      state r m (j+1) (w++emit r j (b::w)) := by
  rw [state,elapsed,q.plus,afterPop,write,state]

theorem unique {r : Source} {m j : Nat} {w : Word} {s t : Nat}
    (e : Event (state r m j w) s) (f : Event (state r m j w) t) : s=t := by
  cases w with
  | nil =>
    have h := (progress e).2
    rw [state,empty] at h
    contradiction
  | cons b w => rw [issued] at e f;exact e.trans f.symm

theorem wired (r : Source) (m j : Nat) (w : Word) :
    let x := state r m j w
    held x 0=decide (w.head?=some true ∧ j%4=m) ∧
      ∃ n, End x n ∧ load x n=table (emit r j w) := by
  dsimp only
  rw [measure,alarm]
  exact ⟨rfl,_,size ..,command ..⟩

end Rule30.HeadRom
