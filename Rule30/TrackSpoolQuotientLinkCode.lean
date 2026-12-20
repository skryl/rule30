import Rule30.TrackSpoolQuotientLinkOrbit
import Rule30.LampStopOctaveCompiler

/-!
One compiled cell. The input-dependent plate sequence ends at the
entrance to the first pair of probes. The second probe and the
recovery sequence depend on the slot type alone. In particular they
contain no copy of the input marker.
-/
namespace Rule30.TrackSpool.Quotient.Link
open LampStop.Octave (Op execute execute_append compile correct)

def pack (q : R) : S := ⟨q.val,by omega⟩
def unpack (q : S) : R := if h : q.val<7 then ⟨q.val,h⟩ else 6

def save : R → S
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7

def restore (k : Key) : S → S
  | 0 => pack k.rank
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6

def load (c : Cell) (i : S) : S :=
  let q := unpack i
  if c.hit q then 0 else save (c.move q)

def emit (k : Key) : List Op := [.s34,.s34,test k.keep,test k.keep]
def recover (k : Key) := emit k ++ compile (restore k)
def place (c : Cell) := compile (load c) ++ recover c.key
def body (v : List Cell) := v.flatMap place

def header (w : Tape) := w.flatMap (advance 3) ++ compile (fun i => pack (mode i))

theorem header_size (w : Tape) : (header w).length=8*w.length+120 := by
  unfold header
  rw [List.length_append,LampStop.Octave.size]
  have g := Quotient.header_size 3 w
  rw [Quotient.header,List.length_append,size_dispatch] at g
  omega

theorem header_read (w : Tape) : execute (header w) 0=pack (enter w) := by
  have g : ∀q,execute (w.flatMap (advance 3)) q=scan 3 q w := by
    induction w with
    | nil => intro q;rfl
    | cons b w ih =>
      intro q
      rw [List.flatMap_cons,execute_append,advance_ok,ih,scan]
      rfl
  rw [header,execute_append,correct,g]
  rfl

theorem place_size (c : Cell) : (place c).length=244 := by
  simp [place,recover,LampStop.Octave.size,emit]

theorem body_size (v : List Cell) : (body v).length=244*v.length := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [body,List.flatMap_cons,List.length_append,place_size,List.length_cons]
    unfold body at ih
    omega

theorem emit_id (k : Key) (i : S) : execute (emit k) i=i := by
  change execute ([test true,test true] ++ [test k.keep,test k.keep]) i=i
  rw [execute_append,twice,twice]

theorem show_hit (c : Cell) (q : R) : decide (load c (pack q)=0)=c.hit q := by
  have g : unpack (pack q)=q := (by decide : ∀q,unpack (pack q)=q) q
  have s : ∀q,save q≠0 := by decide
  simp only [load,g]
  split <;> simp [s, *]

theorem restore_id (c : Cell) (q : R) : restore c.key (load c (pack q))=pack (c.move q) := by
  have g : unpack (pack q)=q := (by decide : ∀q,unpack (pack q)=q) q
  have s : ∀q,restore c.key (save q)=pack q := by
    cases c with | mk k x => cases x <;> cases k <;> decide
  simp only [load,g]
  split
  · rename_i h
    rw [Cell.hit,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.2];rfl
  exact s _

theorem place_step (c : Cell) (q : R) : execute (place c) (pack q)=pack (c.move q) := by
  rw [place,execute_append,recover,execute_append,emit_id,correct,correct,restore_id]

theorem body_step (q : R) (v : List Cell) : execute (body v) (pack q)=pack (walk q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons c v ih =>
    rw [body,List.flatMap_cons,execute_append,place_step,walk]
    exact ih _

end Rule30.TrackSpool.Quotient.Link
