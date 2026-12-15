import Rule30.HiddenTileRestartEntry

/-!
Arbitrary finite chains of certified restarts. Every stage reads
an actual count comparison. The machine consumes a record on a
tie, reports on a difference and stays silent on an empty list.
-/
namespace Rule30.HiddenTile.Restart
open Balance (launch)
open Difference (detector board stop gate)

/-- A quiet entry constrains only the upper part of the proposed
initial row. The lower part can contain further tests. -/
structure Job where
  word : List Bool
  threshold : Nat
  size : Nat
  guard : Row
  room : launch threshold word.length+234≤(↑size:Int)-11
  quiet : ∀ x : Row,
    (∀ i, -11≤i → i<launch threshold word.length+234 → x i=board threshold word i) →
    Safe (fun i => if i<launch threshold word.length+234 then x i else guard i) size

def Job.mismatch (a : Job) := a.word.count true≠a.threshold
def width : List Job → Nat
  | [] => 8
  | a::_ => a.size
def stripe : Row := fun i => decide (i%2=0)
def chain : List Job → Row
  | [] => stripe
  | a::rs => fun i =>
    if i<launch a.threshold a.word.length+234
    then plant a.threshold a.word (width rs) (chain rs) i else a.guard i

theorem safe : ∀ rs : List Job, Safe (chain rs) (width rs)
  | [] => by
    refine ⟨170,0xaaaaaaaa,?_,by decide +kernel⟩
    have z : ∀ i : Fin 8, stripe (-11+↑i.val)=(170:Nat).testBit i.val := by decide +kernel
    exact fun i hi => z ⟨i,hi⟩
  | a::rs => by
    apply a.quiet (plant a.threshold a.word (width rs) (chain rs))
    intro i lo _
    rw [plant,if_neg (by unfold gate stop;omega)]

def State (rs : List Job) (x : Row) := Matches x (chain rs) (width rs)
def done : List Job → Prop
  | [] => False
  | a::_ => a.mismatch

theorem prepared {a : Job} {rs : List Job} {x : Row} (s : State (a::rs) x) :
    Ready x a.threshold a.word (width rs) (chain rs) := by
  intro i hi
  rw [s i (by rw [width];have := a.room;omega),chain];dsimp only;rw [if_pos hi]

theorem empty {x : Row} (s : State [] x) (u : Nat) :
    ∀ i : Int, i≤ -4 → run x u i=decide (i%2=0) := by
  have h : ∀ i : Int, i≤ -4 → run x 0 i=decide (i%2=0) :=
    fun i hi => s i (by rw [width];omega)
  simpa only [Nat.zero_add] using Difference.persistent (a:= -4) (by decide) h u

theorem blank {x : Row} (s : State [] x) (u : Nat) : ¬detector.fires (run x u) := by
  intro bad
  have f := bad ⟨6,by decide⟩
  change run x u (-5)=true at f
  exact Bool.false_ne_true ((empty s u (-5) (by decide)).symm.trans f)

def machine : Simulation List.tail done detector where
  Rel := State
  finish := by
    intro rs x s d
    cases rs with
    | nil => exact d.elim
    | cons a rs => exact (prepared s).different d
  advance := by
    intro rs x s d
    cases rs with
    | nil =>
      refine ⟨1,by decide,?_,fun j _ => blank s j⟩
      change State [] (run x 1)
      intro i hi
      rw [width] at hi
      exact empty s 1 i (by omega)
    | cons a rs =>
      have e := prepared s
      have h : a.word.count true=a.threshold := Classical.byContradiction d
      exact ⟨_,by unfold stop;omega,e.restart h,e.wait h (safe rs)⟩

theorem answer (rs : List Job) {x : Row} (s : State rs x) :
    detector.eventually x ↔ ∃ a∈rs, a.mismatch := by
  induction rs generalizing x with
  | nil =>
    exact iff_of_false (fun ⟨t,f⟩ => blank s t f) (fun ⟨_,h,_⟩ => by cases h)
  | cons a rs ih =>
    have z : Answers (chain rs) (width rs) (∃ b∈rs, b.mismatch) := fun _ q => ih q
    rw [(prepared s).resume (safe rs) z]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨b,r,m⟩)
      · exact ⟨a,.inl rfl,h⟩
      exact ⟨b,.inr r,m⟩
    rintro ⟨b,rfl|r,m⟩
    · exact .inl m
    exact .inr ⟨b,r,m⟩

end Rule30.HiddenTile.Restart
