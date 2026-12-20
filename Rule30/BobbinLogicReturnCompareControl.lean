import Rule30.BobbinLogicReturnCompare

/-! The existing comparator stays a literal prefix of the input.
Only the right length and the target state affect the appended code. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Compare
open HiddenTile.Ivy.Fifo (Word line)
open Tail.Mirror
set_option Elab.async false

def answer (z s : State) : Ordering → Prop
  | .eq => z=s
  | .lt => result z .lt
  | .gt => result z .gt

theorem mismatch (a b : Bool) (h : a≠b) (x y : Word) (s : State) :
    answer (turns (pair (a::x) (b::y) s) 2) s (compare a b) := by
  rw [pop]
  have u := Tail.Mirror.mismatch a b h x y
  have e : Over (Tail.Mirror.Safe (select a b)) ((carry y.length s).map (shift (select a b))) := by
    intro i v
    obtain ⟨d,l,rfl⟩ := List.mem_map.mp v
    exact (show ∀a b d,a≠b → East d → Tail.Mirror.Safe (select a b) (shift (select a b) d) by decide)
      a b d h (safe _ _ d l)
  cases a <;> cases b <;> first | contradiction |
    exact ⟨u.1,u.2.1.join e,List.mem_append.mpr (.inl u.2.2)⟩

theorem compareAt (x y : Word) (s : State) :
    answer (turns (pair (frame x) (frame y) s) (Tail.Mirror.time x y)) s (order x y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      change turns (pair [false] [false] s) (2+2)=s
      rw [turns.add,equal]
      exact finish s
    | cons b y => exact mismatch false true (by decide) [] (b::frame y) s
  | cons a x ih =>
    cases y with
    | nil => exact mismatch true false (by decide) (a::frame x) [] s
    | cons b y =>
      rw [Tail.Mirror.time,frame,frame]
      by_cases g : a=b
      · subst b
        rw [if_pos rfl,show 4=2+2 by rfl,turns.add,turns.add,equal,equal]
        cases a <;> exact ih y
      rw [if_neg g,show 4=2+2 by rfl,turns.add,equal]
      cases a <;> cases b <;> first | contradiction | exact mismatch _ _ g _ _ _

theorem verdict {z s : State} {o : Ordering} (h : answer z s o) :
    drains z ↔ o=.eq ∧ drains s := by
  cases o with
  | eq => change z=s at h;rw [h];simp
  | lt => rw [Tail.Mirror.verdict (o:=.lt) h];simp
  | gt => rw [Tail.Mirror.verdict (o:=.gt) h];simp

def slots (w : Tape) : Word := w.flatMap (fun d => Gate.slot (d+3))
def extra (k : Nat) (s : State) := slots (carry (2*k+1) s)
def tape (x y : Word) (s : State) := Tail.Mirror.input x y ++ extra y.length s

theorem placed (w : Tape) : scan 2 (slots w)=⟨2,w⟩ := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [slots,List.flatMap_cons,scan.append]
    have g := (show ∀d : Digit,scan 2 (Gate.slot (d+3))=⟨2,[d]⟩ by decide +kernel) d
    rw [g]
    exact congrArg (pre [d]) ih

theorem size (y : Word) : (frame y).length=2*y.length+1 := by
  induction y with
  | nil => rfl
  | cons _ _ ih => rw [frame,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem install (x y : Word) (s : State) : scan 0 (tape x y s)=pair (frame x) (frame y) s := by
  rw [tape,scan.append,Tail.Mirror.install,pair,size,extra]
  change pre _ (scan 2 (slots _))=_
  rw [placed]
  rfl

theorem reports (x y : Word) (s : State) :
    let w := Tail.Mirror.input x y ++ extra y.length s
    answer (read w (stamp w (Tail.Mirror.time x y))) s (order x y) := by
  dsimp only
  rw [Fifo.exact,←tape,install]
  exact compareAt x y s

theorem launch (x : Word) (s : State) :
    let w := Tail.Mirror.input x x ++ extra x.length s
    read w (stamp w (Tail.Mirror.time x x))=s := by
  have g := reports x x s
  dsimp only at g
  rw [(sameOrder x x).mpr rfl] at g
  exact g

theorem gate (x y : Word) (s : State) :
    (∃t,line source (Tail.Mirror.input x y ++ extra y.length s) t=[]) ↔ x=y ∧ drains s := by
  rw [Fifo.halt,←tape,install,Depth.drop _ (Tail.Mirror.time x y),verdict (compareAt x y s),sameOrder]

theorem binary (x y w : Word) :
    (∃t,line source (Tail.Mirror.input x y ++ extra y.length (scan 0 w)) t=[]) ↔
      x=y ∧ ∃t,line source w t=[] := by
  rw [gate,Fifo.halt]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Compare
