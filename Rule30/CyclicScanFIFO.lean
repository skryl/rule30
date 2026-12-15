import Rule30.CyclicScanProbe

/-! The generated tape is present on a single row. Reading site −2 at
the occupied arrivals returns that tape in FIFO order. The reactions
form the next source tape from the same orbit. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

/-- Sample both slots of each of a finite number of pending records.
This is a witness to the representation, never a control signal. -/
def gather {α : Type} (read : Nat → List α) (n i : Nat) : Nat → List α
  | 0 => []
  | m+1 => (read (time n i) ++ read (time n i+510)) ++ gather read n (i+1) m

def pairDates (x : Row) (t : Nat) := if run x t 0 then [t,t+6] else []
def column (x : Row) (t : Nat) := run x t (-2)
def dates (x : Row) (n : Nat) := gather (pairDates x) n 0 n
def storageAt (x : Row) (n t : Nat) :=
  CyclicBank.occupied (run x (fresh n)) (↑(fresh n)-↑t-2)
def arriveAt (x : Row) (t : Nat) := CyclicBank.occupied (run x t) (-2)
def outputAt (x : Row) (e : Bool) (t : Nat) := output e (run x (t+6))

theorem gather.map {α β : Type} (f : Nat → List α) (g : α → β) (n i m : Nat) :
    (gather f n i m).map g=gather (fun t => (f t).map g) n i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [gather,gather,List.map_append,List.map_append,ih]

theorem gather.read (w : Input) (f : Nat → List Bool) (g : Pair → List Bool)
    (h : ∀ u r v, w=u++r::v →
      f (time w.length u.length) ++ f (time w.length u.length+510)=g r) :
    gather f w.length 0 w.length=w.flatMap g := by
  have s (u v : Input) (e : w=u++v) : gather f w.length u.length v.length=v.flatMap g := by
    induction v generalizing u with
    | nil => rfl
    | cons r v ih =>
      have m := ih (u++[r]) (by simp [e,List.append_assoc])
      rw [List.length_append,show [r].length=1 by rfl] at m
      rw [List.length_cons,gather,h u r v e,m,List.flatMap_cons]
  exact s [] w rfl

theorem slot.extract {x : Row} {j : Int} {q b : Bool} (h : slot x j q b) :
    CyclicBank.occupied x j=if b then [q,q] else [] := by
  rw [CyclicBank.occupied,h.1,h.2.1,h.2.2]

theorem spatial (w : Input) :
    gather (storageAt (board w) w.length) w.length 0 w.length=w.flatMap emit := by
  apply gather.read
  intro u r v h
  subst w
  obtain ⟨a,b⟩ := generated u v r
  have k : ↑(fresh (u++r::v).length)-↑(time (u++r::v).length u.length)-2=
      ray (u++r::v).length u.length+↑(fresh (u++r::v).length) := by
    unfold ray time east;omega
  rw [storageAt,storageAt,k,show ↑(fresh (u++r::v).length)-↑(time (u++r::v).length u.length+510)-2=
    ray (u++r::v).length u.length+↑(fresh (u++r::v).length)-510 by omega,
    a.extract,b.extract]
  rcases r with ⟨x,y⟩;cases x <;> cases y <;> rfl

theorem simultaneous (w : Input) :
    gather (arriveAt (board w)) w.length 0 w.length=w.flatMap emit := by
  apply gather.read
  intro u r v h;subst w
  obtain ⟨a,b⟩ := arrival u v r
  rw [arriveAt,arriveAt,a.extract,b.extract]
  rcases r with ⟨x,y⟩;cases x <;> cases y <;> rfl

theorem serial (w : Input) :
    (dates (board w) w.length).map (column (board w))=w.flatMap emit := by
  rw [dates,gather.map]
  apply gather.read
  intro u r v h;subst w
  obtain ⟨p,q⟩ := heads u v r
  obtain ⟨a,b⟩ := arrival u v r
  have x : run (board (u++r::v)) (time (u++r::v).length u.length) 0=r.1 := a.2.2
  have y : run (board (u++r::v)) (time (u++r::v).length u.length+510) 0=r.2 := b.2.2
  simp only [pairDates,x,y,emit,CyclicBank.act]
  split
  next h =>
    obtain ⟨j,k⟩ := p h
    split
    next f =>
      obtain ⟨l,m⟩ := q f
      simp only [List.map_cons,List.map_nil,column,j,k,l,m]
    simp only [List.map_cons,List.map_nil,column,j,k]
  split
  next f =>
    obtain ⟨l,m⟩ := q f
    simp only [List.map_cons,List.map_nil,column,l,m]
  rfl

theorem nextTape (w : Input) (e : Bool) :
    gather (outputAt (board w) e) w.length 0 w.length=w.flatMap (result e) := by
  apply gather.read
  intro u r v h;subst w
  obtain ⟨p,q⟩ := routed u v r e
  rw [outputAt,outputAt,p,q,List.append_nil]

theorem fifo (v : List Bool) :
    let w := encode v
    let m := w.length
    let x := code.row v
    let a := gather (storageAt x m) m 0 m
    let b := gather (outputAt x (odd v)) m 0 m
    a=(dates x m).map (column x) ∧
    CyclicBank.move (CyclicBank.beginTape v) v.length=state (odd v) a ∧
    CyclicBank.move (state (odd v) a) a.length=state (odd v) b ∧
    CyclicBank.move (state (odd v) b) b.length=state (odd v) b := by
  dsimp only
  rw [encoded,spatial,serial,nextTape]
  exact ⟨rfl,rounds v⟩

end Rule30.CyclicScan
