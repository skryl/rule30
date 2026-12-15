import Rule30.WatchHeadCanalDilationWord

/-! Empty frames cross the grid without changing the first-pass
output. Thus every generated state agrees with the corresponding
ordinary Bars input at its true command number. -/
namespace Rule30.SparseTag.Square.Dilation
open Strike (D)
open Octet (hole neutral)
open Pivot (domain)
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
set_option maxRecDepth 4500

theorem writes (p : Bool) : Sweep 0 (tile p) 0 (stream (Bars.lettersAt p)) False := by
  cases p
  · exact ((neutral false).join ((written D).join (written D))).iff (by simp)
  exact Bars.loadBar true

theorem copiesWrite (p : Bool) (k : Nat) :
    Sweep 0 (copies (tile p) k) 0 (stream (Bars.tokens (List.replicate k p))) False := by
  induction k with
  | zero => exact idle _
  | succ k ih =>
    rw [copies,List.replicate_succ,Bars.tokens,stream_append]
    exact ((writes p).join ih).iff (by simp)

theorem leadWrites (xs : Bits) : Sweep 0 (lead xs) 0 (stream (Bars.tokens (modes xs))) False := by
  induction xs with
  | nil => exact idle _
  | cons p xs ih =>
    rw [lead,modes,Bars.tokensAppend,stream_append]
    exact ((copiesWrite p 5).join ih).iff (by simp)

theorem dormant (xs : Bits) : Sweep 0 (spare xs) 0 [] False := by
  have u (k : Nat) : Sweep 0 (copies (hole false) k) 0 [] False := by
    induction k with
    | zero => exact idle _
    | succ k ih => exact ((neutral false).join ih).iff (by simp)
  induction xs with
  | nil => exact idle _
  | cons p xs ih =>
    cases p
    · exact ((u 5).join ih).iff (by simp)
    exact ih

theorem existsOutput (n : Nat) (w : Bits) (p : domain n w) :
    ∃y,Sweep 0 w 0 (stream y) False := by
  rcases p with (rfl|⟨i,h,z,rfl⟩)|⟨i,_,rfl⟩
  · exact ⟨_,Square.closed n (more n)⟩
  · exact ⟨_,cancellation n i z (Nat.le_of_lt h)⟩
  exact ⟨_,Pivot.prep n i⟩

def command (n : Nat) (xs : Bits) := Bars.indexAt n (modes xs)
def targetAt (n : Nat) (xs : Bits) := Bars.payloadAt n (5*xs.length)

variable (n : Nat) (xs w : Bits)

theorem late : extent n xs.length+3≤command n xs := by
  rw [command,Bars.indexAt,modeCount];exact Bars.late ..

variable (p : domain n w)
include p

theorem agreement :
    Walk (CTS.initial program (raw xs w)) (extent n xs.length)
      (state program (Bars.input (modes xs) w) (extent n xs.length)) ∧
    Walk (CTS.initial program (Bars.input (modes xs) w)) (extent n xs.length)
      (state program (Bars.input (modes xs) w) (extent n xs.length)) := by
  obtain ⟨y,s⟩ := existsOutput n w p
  have f := Walk.pass (Bars.start s (modes xs))
  rw [Bars.sizeInput n _ w p,modeCount,←extent] at f
  have g := Walk.pass (((leadWrites xs).join (s.join (dormant xs))).iff (by simp : False ∨ False ∨ False ↔ False))
  rw [←raw,length n xs w p,List.append_nil,←stream_append] at g
  have a : state program (Bars.input (modes xs) w) (extent n xs.length)=
      atPhase 0 (stream (Bars.tokens (modes xs)++y)) := f.1
  rw [a]
  exact ⟨g,f⟩

theorem later (i : Nat) (l : extent n xs.length≤i) :
    state program (raw xs w) i=state program (Bars.input (modes xs) w) i := by
  have e := (agreement n xs w p).1.1
  rw [state,state,show i=extent n xs.length+(i-extent n xs.length) by omega,
    Focus.Path.plus,Focus.Path.plus]
  exact congrArg (fun y => iterateSource CTS.next y _) e

theorem marks (i : Nat) :
    Mark (state program (raw xs w) i) ↔ Mark (state program (Bars.input (modes xs) w) i) := by
  by_cases l : i<extent n xs.length
  · have u := agreement n xs w p
    exact iff_of_false (u.1.2 i l) (u.2.2 i l)
  rw [later n xs w p i (by omega)]

theorem source : Reaches (CTS.initial program (raw xs w)) ↔ w=intact n := by
  exact (exists_congr (marks n xs w p)).trans (Bars.source n (modes xs) p)

theorem steady (i : Nat) (a : Couple.Path target (raw xs w) i) :
    ¬CTS.halted (state program (raw xs w) i) := by
  by_cases l : i<extent n xs.length
  · have u := agreement n xs w p
    apply u.1.live _ i l
    by_cases e : w=intact n
    · subst w
      exact (Bars.path n (modes xs)).live _ (by
        have h := late n xs;unfold command at h;omega)
    exact Bars.live n (modes xs) w p e _
  rw [later n xs w p i (by omega)]
  by_cases e : w=intact n
  · subst w
    by_cases h : command n xs<i
    · exact False.elim ((a _ h).2 ((marks n xs _ p _).mpr (Bars.marked n _)))
    exact Bars.steady n _ p i (fun j v => Bars.path n (modes xs) _ (by unfold command at h;omega))
  exact Bars.live n (modes xs) w p e _

omit p in
theorem generated : state program (raw xs (intact n)) (command n xs)=atPhase 3 (targetAt n xs) := by
  rw [later n xs _ (.inl (.inl rfl)) _ (by have := late n xs;omega),
    command,Bars.generated,modeCount];rfl

omit p in
theorem path : Couple.Path target (raw xs (intact n)) (command n xs) := by
  have d : domain n (intact n) := .inl (.inl rfl)
  have v (i : Nat) (l : i<command n xs) : ¬Mark (state program (raw xs (intact n)) i) :=
    fun a => (Bars.path n (modes xs) _ l).2 ((marks n xs _ d i).mp a)
  have z : Walk (CTS.initial program (raw xs (intact n))) (command n xs) (atPhase 3 (targetAt n xs)) :=
    ⟨generated n xs,v⟩
  exact fun i l => ⟨z.live (by simp [atPhase,targetAt,Bars.payloadAt,Bars.remnant]) i l,v i l⟩

end Rule30.SparseTag.Square.Dilation
