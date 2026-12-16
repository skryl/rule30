import Rule30.MovingReelSpoolRead

/-!
Every letter installs both possible output words, interleaved.
A flag consumes one extra empty frame. Its only effect on all
following words is to swap the phase seen by the fixed reader.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin.Track (Controller Kind Ready count kind sweep)

variable {α : Type}

def interleave : List α → List α → Frames α
  | [],[] => []
  | x::u,[] => some x::none::interleave u []
  | [],y::v => none::some y::interleave [] v
  | x::u,y::v => some x::some y::interleave u v

def shift (b : Bool) : Frames α := if b then [none] else []
def flags (c : Controller α) (w : List α) := w.flatMap (fun x=>shift (α:=α) (c.flag x))
def localFrames (c : Controller α) (x : α) := interleave (c.output false x) []
def both (c : Controller α) (x : α) := interleave (c.output false x) (c.output true x)
def toggled (c : Controller α) (x : α) := shift (c.flag x)++both c x

def route (c : Controller α) (w : List α) :=
  match kind c w with
  | .halt => []
  | .localStep => w.flatMap (localFrames c)
  | .prefix => w.flatMap (toggled c)
  | .broadcast => flags c w++w.flatMap (both c)

variable (c : Controller α)

theorem choose (b : Bool) (u v : List α) (r : Frames α) :
    select b (interleave u v++r)=(if b then v else u)++select b r := by
  induction u,v using interleave.induct with
  | case1 => simp [interleave]
  | case2 x u ih | case3 x u ih =>
    cases b <;> simp [interleave,select] at ih ⊢ <;> exact ih
  | case4 x u y v ih =>
    cases b <;> simp [interleave,select] at ih ⊢ <;> exact ih

theorem toggle (b d : Bool) (r : Frames α) : select b (shift d++r)=select (b ^^ d) r := by
  cases b <;> cases d <;> rfl

theorem plain (w : List α) :
    select false (w.flatMap (localFrames c))=w.flatMap (c.output false) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,localFrames,choose,List.flatMap_cons,ih]
    rfl

theorem lookup (w : List α) (b : Bool) :
    select b (w.flatMap (both c))=w.flatMap (c.output b) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,both,choose,List.flatMap_cons,ih]
    cases b <;> rfl

theorem scan (w : List α) (b : Bool) :
    select b (w.flatMap (toggled c))=sweep c b w := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,toggled,List.append_assoc,toggle,both,choose,ih,sweep]
    cases b ^^ c.flag x <;> rfl

theorem votes (w : List α) (r : Frames α) (b : Bool) (h : count c w≤1) :
    select b (flags c w++r)=select (b ^^ w.any c.flag) r := by
  induction w generalizing b with
  | nil => simp [flags]
  | cons x w ih =>
    rw [count,List.filter_cons] at h
    rw [flags,List.flatMap_cons,←flags,List.append_assoc,toggle,List.any_cons]
    cases d : c.flag x with
    | false =>
      rw [d,if_neg (by decide)] at h
      rw [ih _ h];simp
    | true =>
      rw [d,if_pos rfl,List.length_cons] at h
      have m : w.any c.flag=false := by
        apply Bool.eq_false_iff.mpr
        intro p
        obtain ⟨y,a,g⟩ := List.any_eq_true.mp p
        have q := List.mem_filter.mpr ⟨a,g⟩
        have := List.length_pos_of_mem q
        omega
      rw [ih _ (by unfold count;omega),m]
      simp

theorem routed {w : List α} (a : Ready c w) :
    select false (route c w)=DoubleRelay.Bobbin.Track.step c w := by
  rw [route,DoubleRelay.Bobbin.Track.step]
  cases h : kind c w
  · rfl
  · exact plain c _
  · exact scan c _ _
  simp only [votes c w _ false (a.2.2.2 h),Bool.false_xor,lookup]

end Rule30.MovingReel.Spool
