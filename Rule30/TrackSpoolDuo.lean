import Rule30.TrackSpoolForecast
import Rule30.TrackSpoolQuadFixed

/-! A framed controller scan needs one prefix bit and one global
bit, even when the raw stride is large. The second bit is used
only in broadcast mode, where a legal source has at most one
flag. Shadows and padding never change the prefix. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {α β : Type}

structure Mode where
  kind : Kind
  broadcast : Bool
  deriving DecidableEq

def lane (m : Mode) (q : Bool) : Lane :=
  match m.kind with
  | .halt => if q then .rest else .stop
  | .localStep => .even
  | .prefix => if q then .odd else .even
  | .broadcast => if m.broadcast then if q then .after else .before else .even

def event (c : Controller α) : Sym α → Bool
  | .cell lead x => if c.kind x=.halt then lead else c.flag x
  | _ => false

def carry (c : Controller α) (q : Bool) : List (Sym α) → Bool
  | [] => q
  | s::v => carry c (q ^^ event c s) v
def walk (c : Controller α) (f : Bool → Sym α → List β) (q : Bool) :
    List (Sym α) → List β
  | [] => []
  | s::v => f q s ++ walk c f (q ^^ event c s) v
def mode (c : Controller α) (w : List α) (v : List (Sym α)) : Mode :=
  ⟨Track.kind c w,carry c false v⟩

variable {c : Controller α} {k : Kind} {v : List (Sym α)} {w : List α} {b : Bool}

theorem carryXor (c : Controller α) (q : Bool) (v : List (Sym α)) :
    carry c q v=(q ^^ carry c false v) := by
  induction v generalizing q with
  | nil => simp [carry]
  | cons s v ih =>
    rw [carry,carry,ih,ih (false ^^ _)]
    simp [Bool.xor_assoc]

theorem carryAppend (c : Controller α) (q : Bool) (u v : List (Sym α)) :
    carry c q (u++v)=carry c (carry c q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons s u ih => rw [List.cons_append,carry,carry,ih]

theorem walkAppend (c : Controller α) (f : Bool → Sym α → List β) (q : Bool)
    (u v : List (Sym α)) :
    walk c f q (u++v)=walk c f q u ++ walk c f (carry c q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons s u ih => rw [List.cons_append,walk,walk,carry,ih,List.append_assoc]

def Aligned (c : Controller α) (k : Kind) (v : List (Sym α)) :=
  ∀b x,Sym.cell b x∈v → c.kind x=k

theorem uniform (g : Packed b w v) (e : ∀x∈w,c.kind x=k) : Aligned c k v := by
  induction g with
  | done => simp [Aligned]
  | guard _ ih => simpa [Aligned] using ih e
  | junk _ ih => simpa [Aligned] using ih e
  | shadow _ ih => simpa [Aligned] using ih e
  | @cell b x w v _ ih =>
    intro j y h
    rcases List.mem_cons.mp h with u|u
    · cases u;exact e _ List.mem_cons_self
    exact ih (fun t l => e t (List.mem_cons_of_mem _ l)) _ _ u

theorem broadcast (g : Packed b w v) (e : ∀x∈w,c.kind x=.broadcast)
    (l : Track.count c w≤1) : carry c false v=w.any c.flag := by
  induction g with
  | done => rfl
  | guard _ ih => exact ih e l
  | junk _ ih => exact ih e l
  | shadow _ ih => exact ih e l
  | @cell b x w v _ ih =>
    have p := e x List.mem_cons_self
    have a : ∀y∈w,c.kind y=.broadcast := fun t u => e t (List.mem_cons_of_mem _ u)
    rw [carry,event,p,if_neg (by decide),List.any_cons]
    cases d : c.flag x
    · simp [Track.count,d] at l
      simpa using ih a l
    simp [Track.count,d] at l
    have f : w.any c.flag=false := by
      cases h : w.any c.flag
      · rfl
      obtain ⟨y,m,g⟩ := List.any_eq_true.mp h
      exact g.symm.trans (l y m)
    have u : w.filter c.flag=[] := by simpa using l
    rw [carryXor,ih a (by simp [Track.count,u]),f];rfl

theorem start (g : Packed true w v) (e : Ready c w) :
    lane (mode c w v) false=entry c w := by
  simp only [mode,lane,entry]
  cases d : Track.kind c w <;> try rfl
  simp [broadcast g (fun x u => (e.2.1 x u).trans d) (e.2.2.2 d)]

theorem move (m : Mode) (q : Bool) (s : Sym α)
    (a : Aligned c m.kind (s::v)) (l : legal c (lane m q) s) :
    lane m (q ^^ event c s)=Track.next c (lane m q) s := by
  cases s with
  | cell b x =>
    have j := a b x List.mem_cons_self
    rcases m with ⟨k,g⟩
    change c.kind x=k at j
    cases k <;> cases g <;> cases b <;> cases q <;> cases d : c.flag x <;>
      simp [lane,legal,j,event,Track.next,d] at *
  | _ => simp [event,Track.next]

end Rule30.TrackSpool.Duo
