import Rule30.ForwardQuarterClock

/-!
A source at r reverses every P ticks. The target at u reverses
every 2P. The source has just been written by the preceding stage.
The new target bit equals the next load literally, with no sign or
phase correction. The read two or one rays below u supplies a
literal control. Its fixed sign may differ from the source sign.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (flipSite Through)

def visit (x : Tape) (p k : Nat) := steps x (p*k)

def fromBit (x : Tape) (r b : Nat) := steps x b r
def loaded (x : Tape) (u : Nat) (d : Dates) := steps x d.load u
def written (x : Tape) (u : Nat) (d : Dates) := steps x d.finish u
def issue (x : Tape) (u : Nat) (d : Dates) := loaded x u d ^^ written x u d
def signal (x : Tape) (u : Nat) (d : Dates) := pulse x u d.read

def site (x : Tape) (p u : Nat) (d : Dates) :=
  if signal x u d then controlSite (steps x d.read) u
  else controlSite (steps (steps x p) d.read) u

def code (x : Tape) (r u b : Nat) (d : Dates) := fromBit x r b ^^ issue x u d
def sign (x : Tape) (u : Nat) (d : Dates) := signal x u d ^^ issue x u d

structure Stage (x : Tape) (p r u b : Nat) (d : Dates) : Prop where
  source : Point x p r
  target : Point x (p+p) u
  timing : d=clock x p u (b+2)

variable {x : Tape} {p r u b k : Nat} {d : Dates}

theorem visit_next (x : Tape) (p k : Nat) :
    visit x p (k+1)=steps (visit x p k) p := by
  rw [visit,visit,Nat.mul_succ,steps_add]

theorem Stage.burst (h : Stage x p r u b d) : Burst x p u (b+2) d := by
  rw [h.timing]
  exact scheduled h.target _

theorem Stage.rotate (h : Stage x p r u b d) : Stage (steps x p) p r u b d :=
  ⟨h.source.shift _,h.target.shift _,by rw [fixed h.target,h.timing]⟩

theorem Stage.repeat (h : Stage x p r u b d) (k : Nat) :
    Stage (visit x p k) p r u b d := by
  induction k with
  | zero => rw [visit,Nat.mul_zero,steps];exact h
  | succ k ih => rw [visit_next];exact ih.rotate

theorem Stage.source_step (h : Stage x p r u b d) :
    fromBit (steps x p) r b=(!fromBit x r b) := h.source.flip b

theorem Stage.reload (h : Stage x p r u b d) :
    loaded (steps x p) u d=written x u d := h.burst.next.symm

theorem Stage.reverse (h : Stage x p r u b d) :
    written (steps x p) u d=(!loaded x u d) := by
  rw [←h.rotate.reload,←steps_add]
  exact h.target.flip _

theorem Stage.alternate (h : Stage x p r u b d) :
    issue (steps x p) u d=(!issue x u d) := by
  rw [issue,issue,h.reload,h.reverse,Bool.xor_not,Bool.xor_comm]

theorem Stage.invert (h : Stage x p r u b d) :
    signal (steps x p) u d=(!signal x u d) :=
  (show ∀ x y : Bool, x≠y → y=(!x) by decide) _ _ h.burst.different

theorem Stage.site (h : Stage x p r u b d) :
    ForwardQuarter.site (steps x p) p u d=ForwardQuarter.site x p u d := by
  have g : controlSite (steps (steps (steps x p) p) d.read) u=
      controlSite (steps x d.read) u := by
    have := h.target.room
    rw [controlSite,controlSite,←steps_add x p p,h.target.low _ (by omega)]
  rw [ForwardQuarter.site,ForwardQuarter.site,h.invert,g]
  cases signal x u d <;> rfl

theorem Stage.stable (h : Stage x p r u b d) (k : Nat) :
    ForwardQuarter.site (visit x p k) p u d=ForwardQuarter.site x p u d ∧
    code (visit x p k) r u b d=code x r u b d ∧
    sign (visit x p k) u d=sign x u d := by
  induction k with
  | zero => rw [visit,Nat.mul_zero,steps];exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have a := h.repeat k
    rw [visit_next,a.site]
    unfold code sign at *
    rw [a.source_step,a.alternate,a.invert]
    simpa [Bool.not_xor,Bool.xor_not] using ih

theorem Stage.control (h : Stage x p r u b d) :
    let j := ForwardQuarter.site x p u d
    (j=u-1 ∨ j=u-2) ∧ steps x d.read j=signal x u d ∧
    (signal x u d=false →
      steps (flipSite (steps x d.read) j) (d.finish-d.read) u=(!written x u d)) := by
  have a := h.invert
  unfold ForwardQuarter.site
  cases g : signal x u d with
  | false =>
    have e : drive (steps (steps x p) d.read) u=true := by
      change signal (steps x p) u d=true
      rw [a,g];rfl
    have f := ForwardQuarter.control (x:=steps x d.read) g e
    have m := sensitive (Nat.le_trans (by decide) h.target.room) (x:=steps x d.read)
      g e h.burst.tail h.rotate.burst.tail
    rw [←steps_add x d.read (d.finish-d.read),Nat.add_sub_of_le (Nat.le_of_lt h.burst.order.2.2)] at m
    exact ⟨f.1,f.2.1,fun _ => m⟩
  | true =>
    have e : drive (steps (steps x p) d.read) u=false := by
      change signal (steps x p) u d=false
      rw [a,g];rfl
    have f := ForwardQuarter.control (y:=steps x d.read) e g
    exact ⟨f.1,f.2.2,by intro g;contradiction⟩

theorem Stage.execute (h : Stage x p r u b d) (k : Nat) :
    let y := visit x p k
    let z := visit x p (k+1)
    let j := ForwardQuarter.site x p u d
    let q := fromBit y r b ^^ code x r u b d
    q=(steps y d.read j ^^ sign x u d) ∧
    written y u d=(loaded y u d ^^ q) ∧
    loaded z u d=written y u d ∧
    fromBit z r b=(!fromBit y r b) ∧
    (steps y d.read j=false →
      steps (flipSite (steps y d.read) j) (d.finish-d.read) u=(!written y u d)) := by
  have a := h.repeat k
  obtain ⟨f,g,l⟩ := h.stable k
  dsimp only
  rw [visit_next,←f,←g,←l,a.control.2.1]
  refine ⟨?_,?_,a.reload,a.source_step,a.control.2.2⟩
  · simp [code,sign,←Bool.xor_assoc]
  exact (show ∀ a b c : Bool, b=(a ^^ (c ^^ (c ^^ (a ^^ b)))) by decide)
    (loaded _ _ _) (written _ _ _) (fromBit _ _ _)

theorem Stage.four (h : Stage x p r u b d) (k : Nat) (a v : Bool) :
    ∃ i<4, fromBit (visit x p (k+i)) r b=a ∧ loaded (visit x p (k+i)) u d=v := by
  have f : ∃ i<2, fromBit (visit x p (k+i)) r b=a := by
    by_cases e : fromBit (visit x p k) r b=a
    · exact ⟨0,by decide,e⟩
    refine ⟨1,by decide,?_⟩
    rw [visit_next,(h.repeat k).source_step]
    exact (show ∀ x y : Bool, x≠y → (!x)=y by decide) _ _ e
  obtain ⟨i,l,q⟩ := f
  by_cases w : loaded (visit x p (k+i)) u d=v
  · exact ⟨i,by omega,q,w⟩
  have t := h.repeat (k+i)
  refine ⟨i+2,by omega,?_⟩
  rw [←Nat.add_assoc,visit_next,visit_next,t.rotate.source_step,t.source_step,
    Bool.not_not,t.rotate.reload,t.reverse]
  exact ⟨q,(show ∀ x y : Bool, x≠y → (!x)=y by decide) _ _ w⟩

end Rule30.ForwardQuarter
