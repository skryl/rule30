import Rule30.TrackSpoolQuotientDelaySpreadTag

/-!
For every cyclic tag program, all enabled flags and all payload bits
of one sweep can be literal Rule 30 cells at once. The sampling offsets
use only the program, phase and input length. The observer's remaining
job is to skip disabled groups and concatenate in order. It does not
solve a system of arithmetic equations or measure a travel time.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
open Order (Word)

def gather (p : CTS.Program) (i : Fin p.size) : Nat → Word → Word
  | 0,_ => []
  | n+1,x =>
    let k := (p.rules i).length+1
    let row := x.take k
    (if row.headD false then row.tail else []) ++
      gather p (Tag.next (p:=p) i) n (x.drop k)

theorem gathered {p : CTS.Program} (i : Fin p.size) (w : Word) :
    gather p i w.length (entries p i w)=Tag.writes p i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [entries,List.length_cons,gather,←length (p.rules i) b,
      List.take_left,List.drop_left,ih,Tag.writes]
    cases b
    · simp [record,List.replicate_succ]
    rfl

namespace Layout

def scan (l : Layout) (n : Nat) (x : Row) : Word :=
  List.ofFn fun k : Fin n => x (l.site k.val)
def source (l : Layout) (p : CTS.Program) (i : Fin p.size) (w : Word) :=
  board (l.load p i 0 true w) (l.pos (Spread.width p i w.length))
def date (l : Layout) (p : CTS.Program) (i : Fin p.size) (w : Word) :=
  time (l.load p i 0 true w) (l.pos (Spread.width p i w.length))
def queue (l : Layout) (p : CTS.Program) (i : Fin p.size) (n : Nat) (y : Row) : CTS.Config p :=
  ⟨Tag.rotate (p:=p) i n, gather p i n (l.scan (Spread.width p i n) y)⟩

variable (l : Layout) {p : CTS.Program} (i : Fin p.size) (w : Word)

theorem detect : mark (frame (l.source p i w) (l.date p i w)) 0 ∧
    ∀r<l.date p i w,¬mark (frame (l.source p i w) r) 0 :=
  Spread.first _ _

theorem enable :
    frame (l.source p i w) (l.date p i w) 8=w.headD false := by
  unfold source date frame
  rw [Spread.head,l.cost,parity,Bool.true_and]
  cases w.headD false <;> simp <;> omega

theorem display :
    l.scan (Spread.width p i w.length) (frame (l.source p i w) (l.date p i w))=
      entries p i w := by
  apply List.ext_getElem (by rw [scan,List.length_ofFn,space])
  intro k _ h
  simp only [scan,List.getElem_ofFn]
  have e := l.literal _ _ (l.quotient i w) k h
  rw [space] at e
  exact e

theorem result :
    l.queue p i w.length (frame (l.source p i w) (l.date p i w))=Tag.state p i w := by
  have a := Tag.sweep (p:=p) i w []
  rw [List.append_nil,List.nil_append] at a
  rw [queue,l.display,gathered,Tag.state,a]

theorem earliest {r : Nat} (h : mark (frame (l.source p i w) r) 0)
    (f : ∀k<r,¬mark (frame (l.source p i w) k) 0) :
    l.queue p i w.length (frame (l.source p i w) r)=Tag.state p i w := by
  obtain ⟨a,b⟩ := l.detect i w
  have e : r=l.date p i w := by
    have u : ¬r<l.date p i w := fun h' => b r h' h
    have v : ¬l.date p i w<r := fun h' => f _ h' a
    omega
  rw [e,l.result]

theorem finite :
    ∃k, (∀j,j< -1 → l.source p i w j=false) ∧
      ∀j,k≤j → l.source p i w j=false := ⟨_,tails _ _⟩

end Layout
end Rule30.TrackSpool.Quotient.Delay.Spread
