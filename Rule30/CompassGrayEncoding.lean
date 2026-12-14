import Rule30.CompassGrayBranch

/-!
Both input words and an independent saved word occupy one finite
patch on blank tails. Every command gives the entire next patch in
moving coordinates. The readout needs no initial register values.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Pulse (Word pack parse)
open Four.Signed (digits)
open Tally (Task board)
open Ruler (frame)

namespace Panel
variable (q : Panel)

def load (u : Words) := q.mount q.cap u.rank
def cost (u : Words) := q.span u.rank
def elapsed (u : Words) (m : Nat) := q.laps u.rank m

theorem transition (u : Words) :
    0<q.cost u ∧ frame (q.load u) (q.cost u)=q.load (next u) := by
  have p := q.positive 0 u.rank
  rw [Tally.Board.cost,if_pos rfl] at p
  have e := q.again u.rank 1
  simp only [Tally.Board.laps,Nat.zero_add,Nat.add_zero] at e
  refine ⟨by unfold cost;omega,?_⟩
  rw [load,cost,q.moved,e,load,advance]
  rfl

theorem simulation (u : Words) (m : Nat) :
    m≤q.elapsed u m ∧ frame (q.load u) (q.elapsed u m)=q.load (iterateSource next u m) := by
  refine ⟨q.progress _ _,?_⟩
  rw [load,elapsed,q.moved,q.again,load,serial,rankAt]
  rfl

theorem live (u : Words) (m : Nat) :
    let n := u.rank+m
    let t := q.elapsed u m
    let row := q.load u
    let x := q.rowAt n
    frame row t=PhaseReader.atSite x q.r ∧
    ∀ j≤index n,
      let d := q.delayAt j
      let r := q.receiver j-q.r
      let s := q.selector j-q.r
      run row t (r+↑t)=q.old n j ∧ run row t (s+↑t)=switch n j ∧
      run row (t+d) (r+↑(t+d:Nat))=(q.old n j ^^ switch n j) ∧
      (run row (t+d) (r+↑(t+d:Nat)) ^^ q.correction n j)=
        (iterateSource next u (m+1)).record j := by
  have h : frame (q.load u) (q.elapsed u m)=PhaseReader.atSite (q.rowAt (u.rank+m)) q.r := by
    rw [load,elapsed,q.moved,q.again];rfl
  refine ⟨h,?_⟩
  intro j hj
  let n := u.rank+m
  let t := q.elapsed u m
  have g (r : Int) : run (q.load u) t (r-q.r+↑t)=q.rowAt n r := by
    change frame (q.load u) t (r-q.r)=_
    rw [h,PhaseReader.atSite,show q.r+(r-q.r)=r by omega]
  have w : run (q.load u) (t+q.delayAt j) (q.receiver j-q.r+↑(t+q.delayAt j:Nat))=
      q.result n j := by
    change frame (q.load u) (t+q.delayAt j) (q.receiver j-q.r)=_
    rw [Ruler.add,h,frame,PhaseReader.shift,←Int.add_assoc,show q.r+(q.receiver j-q.r)=q.receiver j by omega]
    rfl
  obtain ⟨_,a,b,_,c⟩ := q.action hj
  dsimp only
  rw [g,g,w,serial,←Nat.add_assoc]
  exact ⟨rfl,a,by rw [b,a],c⟩

end Panel

def input (u : Words) (data : Word) := pack (digits u.x) (pack (digits u.y) data)

def task (w : Word) : Task :=
  let (x,t) := parse w
  let (y,data) := parse t
  ⟨0,(board 0 data).cap,(Words.mk (Watched.pack x) (Watched.pack y)).rank,data⟩

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := (task w).start
  data w := (task w).patch

theorem encoded (u : Word) : code.row u=(task u).installed := by
  let d := task u
  funext j
  rw [Encoding.row]
  change (if j<d.start then Watched.code.right.read (d.start-j-1).toNat else
    let k := (j-d.start).toNat
    if h : k<d.patch.length then d.patch.get ⟨k,h⟩
    else Watched.code.right.read (k-d.patch.length))=d.installed j
  split
  · rename_i h
    rw [d.outside _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [Task.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show d.start+↑(j-d.start).toNat=j by omega]
  rename_i h
  simp only [Task.patch,List.length_ofFn] at h
  rw [d.outside _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem prepare (u : Words) (data : Word) :
    code.row (input u data)=Panel.load (board 0 data) u := by
  rw [encoded]
  simp only [task,input,Pulse.parsed,Tally.digits_eq]
  rfl

def decode (k r : Nat) (x : Row) : Words × Word :=
  let p := Tally.decode 0 k r x
  (state p.2.1,p.2.2)

def radius (u : Words) (data : Word) :=
  Tally.radius 0 (board 0 data).cap u.rank data

theorem read (u : Words) (data : Word) :
    decode data.length (radius u data) (Panel.load (board 0 data) u)=(u,data) := by
  rw [decode,Panel.load,radius,Tally.exact_read 0 u.rank data (Nat.le_refl _) (Nat.le_refl _)]
  simp only [atRank]

theorem width (u : Words) (data : Word) (m : Nat) :
    radius (iterateSource next u m) data=
      radius u data+2*Panel.elapsed (board 0 data) u m := by
  unfold radius Tally.radius Panel.elapsed
  rw [serial,rankAt]
  let q := board 0 data
  have f (i : Nat) : Tally.tick q q.cap (u.rank+i)=
      Tally.tick q q.cap u.rank+q.laps u.rank i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [←Nat.add_assoc,Tally.tick,Tally.jump,Nat.mul_add,Tally.Board.laps]
      unfold Tally.tick Tally.Board.span at *
      omega
  rw [f]
  unfold q
  omega

theorem loop (u : Words) (data : Word) (m : Nat) :
    let q : Panel := board 0 data
    let t := q.elapsed u m
    let x := frame (code.row (input u data)) t
    m≤t ∧ x=q.load (iterateSource next u m) ∧
      decode data.length (radius u data+2*t) x=(iterateSource next u m,data) := by
  let q : Panel := board 0 data
  obtain ⟨a,b⟩ := q.simulation u m
  rw [prepare]
  refine ⟨a,b,?_⟩
  rw [b,←width]
  exact read _ _

end Rule30.Rotor.Front.Pair.Compass.Gray
