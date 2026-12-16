import Rule30.CopperGuardForkSocket

/-!
At every command of the mounted run there is a genuine moving
parse. Each live state has exactly one raw duration. Flipping the
physical head excludes all old-head parses at the chosen contact.
-/
namespace Rule30.Copper.GuardFork.Socket
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (State parse Move age)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (live state)
open Ruler (frame)

variable (q : Socket) (v : Word)

theorem header (i : Int) (h : 0≤i) : q.seed v i=q.base i := by
  rw [q.above _ _ (Int.le_trans q.east h)]
  exact q.clock.fixed _ _ h

theorem stable (i : Int) (h : 0≤i) : frame (q.seed v) q.period i=q.seed v i := by
  rw [Ruler.same (q.header v) _ _ h,q.returns _ h,q.header _ _ h]

def sender : Clock where
  x := q.seed v
  d := 0
  P := q.period
  E := age 0 v
  B j := Copper.locate (q.seed v) 0 q.west (q.period*2^j)
  H := q.stable v
  L j := Copper.found (q.left v) (by have := q.east;unfold west port Copper.port;omega)
    (q.dyad j)

theorem loaded : Queue.Binary.Loaded (q.sender v) q.prog := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h a
  rw [List.getElem_ofFn]
  change q.seed v (0+↑i)=_
  rw [q.header _ _ (by omega),base,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega,List.getElem?_eq_getElem a]
  rfl

theorem tap : (q.sender v).tap (q.command+1)=q.ray := by
  have h := q.clock.front (q.entry v) (q.command+1)
  rw [q.clock.add] at h
  exact ((q.sender v).change _).unique (GuardMeet.transfer h
    (fun i l => q.above v i (Int.le_of_lt l)))

def strobe := Queue.Binary.elapsed q.prog v
def time (i : Nat) := q.period*q.strobe v i
def reads (i : Nat) :=
  let c := q.sender v
  let s := state q.prog v i
  let u := q.strobe v i
  State c s u ∧ parse c q.width (c.row u) i s.tape=true

theorem atTime (i : Int) :
    (q.sender v).row q.elapsed i=run (q.seed v) q.tick (i+↑q.tick) := rfl

theorem genuine {i : Nat} (e : live q.prog v i) : q.reads v i := by
  obtain ⟨a,g,l⟩ := Queue.Binary.reaches (c:=q.sender v) rfl e
  exact ⟨⟨_,a,g,l⟩,(Queue.Binary.parsed _ g l ..).mpr ⟨rfl,rfl⟩⟩

theorem advance {i : Nat} (e : live q.prog v (i+1)) :
    let c := q.sender v
    let u := q.strobe v i
    let s := state q.prog v i
    q.reads v i ∧ ∃ j, 0<j ∧ (∀ d,Move c (shape q.prog) (c.row u) d ↔ d=j) ∧
      u+j=q.strobe v (i+1) ∧ State c (CTS.next s) (u+j) := by
  obtain ⟨a,r,h⟩ := Queue.Binary.move (q.loaded v) rfl e
  exact ⟨⟨a,r⟩,h⟩

theorem earlier {i j : Nat} (e : live q.prog v j) (a : i<j) :
    q.time v i<q.time v j :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (q.loaded v) rfl e a) (Nat.two_pow_pos _)

def edit := Copper.flip (run (q.seed v) q.tick) (q.port+31)

variable {v} {b : Bool}

theorem sync (a : q.Meets v b) : q.strobe v q.command=q.elapsed := by
  obtain ⟨_,y,h,z⟩ := a
  rw [strobe,Queue.Binary.elapsed,h,←z,Nat.add_sub_cancel_left]

theorem event (a : q.Meets v b) :
    let c := q.sender v
    q.reads v q.command ∧ q.time v q.command=q.tick ∧ c.row q.elapsed (c.tap (q.command+1))=b := by
  refine ⟨q.genuine v (fun i h => a.1 i (by omega)),?_,?_⟩
  · rw [time,q.sync a];rfl
  rw [q.tap,q.atTime,q.position,q.contact a]

theorem erased (a : q.Meets v b) (k : Nat) (w : Word) :
    ¬parse (q.sender v) q.width (fun i => q.edit v (i+↑q.tick)) k (b::w)=true := by
  obtain ⟨y,_,h⟩ := a.2
  have z : (q.sender v).E+q.elapsed=age q.command (b::y) := h
  apply Queue.Binary.noHead z
  rw [q.tap]
  constructor
  · dsimp only
    rw [q.atTime,q.position,edit,Copper.flip,if_pos rfl,q.contact a]
    cases b <;> decide
  intro i l
  rw [q.atTime]
  dsimp only
  rw [edit,Copper.flip,if_neg (by have := q.position;omega)]

end Rule30.Copper.GuardFork.Socket
