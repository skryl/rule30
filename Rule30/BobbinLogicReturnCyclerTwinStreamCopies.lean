import Rule30.BobbinLogicReturnCyclerTwinStreamBuffer

/-! A binary installation with literal copies of the same
initial bank, separated by arbitrary fixed texts. On every bit
all banks update together. The waiting texts need no bank counts. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

inductive Template where
  | text (u : Tape)
  | copy
  | append (a b : Template)

def render (v : Word) : Template → Tape
  | .text u => u
  | .copy => bank v
  | .append a b => render v a++render v b

def raw (v w : Word) : Template → Word
  | .text u => buffer u 0 w
  | .copy => Energy.literal 0 (bank v)
  | .append a b => raw v w a++raw v w b

def build (f : Template) (v w : Word) := raw v w f++pieces [] 0 w

theorem written (f : Template) (v w : Word) :
    ∃u,scan 0 (raw v w f)=⟨0,u⟩ ∧ Sends (path w) u (path w) (render (run v w) f) := by
  induction f with
  | text x => exact ⟨_,readBuffer _ _ _,waiting x 0 w⟩
  | copy => exact ⟨_,Energy.install _ _,banks _ _⟩
  | append a b ia ib =>
    obtain ⟨u,x,i⟩ := ia
    obtain ⟨y,z,j⟩ := ib
    exact ⟨_,joinScan x z,i.join j⟩

theorem computed (f : Template) (v w : Word) :
    turns (scan 0 (build f v w)) (5*w.length)=⟨0,render (run v w) f⟩ := by
  obtain ⟨u,i,j⟩ := written f v w
  have d := j.join (close (available [] w))
  rw [List.append_nil] at d
  have t := Scale.closes (p:=0) (q:=0) (a:=u++delayed [] 0 w) (i:=path w)
    (by rw [d.1,wrap])
  rw [build,joinScan i (scanPieces _ _ _),←length,t,d.2]

theorem bufferWidth (e : Tape) (n : Nat) (v w : Word) (l : v.length=w.length) :
    (buffer e n v).length=(buffer e n w).length := by
  induction v generalizing n w with
  | nil =>
    have i := List.length_eq_zero_iff.mp l.symm
    rw [i]
  | cons a v ih =>
    cases w with
    | nil => simp at l
    | cons b w =>
      simp only [buffer,List.length_append]
      rw [samePin _ _ a,samePin _ _ b,samePin _ bridge a,samePin _ bridge b,
        ih (n+5) w (Nat.succ.inj l)]

theorem sameWidth (f : Template) (v w z : Word) (l : w.length=z.length) :
    (build f v w).length=(build f v z).length := by
  have i : (raw v w f).length=(raw v z f).length := by
    induction f with
    | text u => exact bufferWidth _ _ _ _ l
    | copy => rfl
    | append a b ia ib => simp only [raw,List.length_append,ia,ib]
  rw [build,build,List.length_append,List.length_append,i,widthPieces _ _ _ l]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
