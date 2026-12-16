import Rule30.HiddenTileHollyApexResidueSource
import Rule30.HiddenTileHollyApexResidueTerminal

/-! Two equal-duration instructions, one for each letter. The next
instruction changes the meaning of the sixteen possible phases.
All sixteen states are reachable and distinguishable on the suffix. -/
namespace Rule30.TagRelay.Apex.Bank.Residue
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin.Fifo (Digit)
open Rule30.TagRelay.Sixteen.Switch (Program)
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000

def keep : Program :=
  [.spin 4,.key false,.spin 4,.wide true,.spin 12,.wide false,.spin 13,
   .key false,.spin 2,.wide true,.spin 2,.key false,.spin 9,.key false,.wide false,.spin 11]
def shift : Program :=
  [.spin 1,.wide true,.key false,.spin 19,.wide false,.spin 13,
   .key false,.spin 2,.wide true,.spin 2,.key false,.spin 9,.key false,.wide false,.spin 11]
def splitter : Program :=
  [.spin 37,.key false,.spin 2,.wide true,.spin 6,.wide true,.spin 3,
   .key false,.spin 14,.wide true,.spin 8,.wide false,.wide true,.spin 4]

def byte (b : Bool) := Bridge.command (if b then shift else keep)
def series (w : Word) := w.map byte
def before (u v : Word) := series u ++ [Bridge.command splitter] ++ series v
def program (u v : Word) := before u v ++ [terminal]

def first (q : Digit) : Nibble := [5,2,6,12,15][q.val]!
def post (a b : Digit) : Nibble :=
  [[3,11,10,1,9],[8,7,0,13,4],[15,5,2,6,12],[14,14,14,14,14],
    [12,15,5,2,6]][a.val]![b.val]!

theorem keepSame (i : Nibble) : Bridge.station keep i=i := by decide +revert +kernel
theorem leftStep (q : Digit) : Bridge.station shift (first q)=first (q+1) := by
  decide +revert +kernel
theorem rightStep (a b : Digit) : Bridge.station shift (post a b)=post a (b+1) := by
  decide +revert +kernel
theorem changeover (q : Digit) : Bridge.station splitter (first q)=post q 0 := by
  decide +revert +kernel
theorem decision (a b : Digit) : vote (post a b)=accepts a b := by decide +revert +kernel
theorem full (i : Nibble) : ∃a b : Digit,post a b=i := by
  apply Classical.byContradiction
  intro u
  exact (by decide +kernel : ∀r : Nibble,¬∀p q,post p q≠r) i (fun p q t => u ⟨p,q,t⟩)
theorem distinct (a b c d : Digit) (h : post a b≠post c d) :
    ∃k : Digit,accepts a (b+k)≠accepts c (d+k) := by
  have z : ∀p q r s,post p q≠post r s → ¬∀k,accepts p (q+k)=accepts r (s+k) :=
    by decide +kernel
  apply Classical.byContradiction
  intro u
  exact z a b c d h (fun k => Classical.byContradiction fun t => u ⟨k,t⟩)

theorem left (w : Word) (q : Digit) : Sequence.eval (series w) (first q)=first (read q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [series,List.map_cons,Sequence.eval]
    cases b
    · change Sequence.eval _ (Bridge.station keep (first q))=_
      rw [keepSame]
      exact ih _
    change Sequence.eval _ (Bridge.station shift (first q))=_
    rw [leftStep]
    exact ih _

theorem right (w : Word) (a q : Digit) :
    Sequence.eval (series w) (post a q)=post a (read q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [series,List.map_cons,Sequence.eval]
    cases b
    · change Sequence.eval _ (Bridge.station keep (post a q))=_
      rw [keepSame]
      exact ih _
    change Sequence.eval _ (Bridge.station shift (post a q))=_
    rw [rightStep]
    exact ih _

theorem computed (u v : Word) : Sequence.eval (before u v) 5=post (weight u) (weight v) := by
  rw [before,Sequence.eval_append,Sequence.eval_append,show (5:Nibble)=first 0 by rfl,left]
  change Sequence.eval _ (Bridge.station splitter (first (read 0 u)))=_
  rw [changeover,right]
  rfl

theorem result (u v : Word) : Sequence.eval (program u v) 5=5 ↔ exhausts u v := by
  rw [program,Sequence.eval_append,computed,sourceResult]
  change output (vote (post _ _))=5 ↔ _
  rw [decision]
  exact (by decide +kernel : ∀p,output p=5 ↔ p=true) _

theorem duration (w : Word) : Sequence.size (series w)=40099*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : (byte b).cost=40099 := by cases b <;> rfl
    rw [series,List.map_cons,Sequence.size,h,←series,ih,List.length_cons]
    omega

theorem elapsed (u v : Word) :
    Sequence.size (before u v)=40099*(u.length+v.length)+40100 := by
  rw [before,Sequence.size_append,Sequence.size_append,duration,duration,
    show Sequence.size [Bridge.command splitter]=40100 by rfl]
  omega

theorem total (u v : Word) :
    Sequence.size (program u v)=40099*(u.length+v.length)+80206 := by
  exact (Sequence.size_append (before u v) [terminal]).trans ((congrArg (fun n => n+40106)
    (elapsed u v)).trans (Nat.add_assoc _ 40100 40106))

def Safe (c : Command) := Beacon.Long.Fits 42 c ∧ 40099≤c.cost ∧ c.cost≤40106

theorem bridgeSafe (p : Program) (d : 3179≤Bridge.gap p ∧ Bridge.gap p≤3180)
    (l : 40099≤Bridge.date p) (r : Bridge.date p≤40106) : Safe (Bridge.command p) := by
  refine ⟨?_,l,r⟩
  intro x y i g
  change Ready x (Bridge.drive p y) i at g
  change Beacon.Long.Frame 42 x (Bridge.date p) i
  rw [Bridge.drive,Cross.issue] at g
  exact Beacon.Long.standard g (by omega) (by unfold Beacon.Long.length;omega)
    (by omega) (by omega)

theorem fits (u v : Word) : ∀c∈program u v,Safe c := by
  have l (w : Word) : ∀c∈series w,Safe c := by
    intro c h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    cases b
    · exact bridgeSafe keep (by decide) (by decide) (by decide)
    exact bridgeSafe shift (by decide) (by decide) (by decide)
  intro c h
  simp only [program,before,List.mem_append,List.mem_singleton] at h
  rcases h with ((h|rfl)|h)|rfl
  · exact l _ _ h
  · exact bridgeSafe splitter (by decide) (by decide) (by decide)
  · exact l _ _ h
  exact ⟨terminalFits,by decide,by decide⟩

end Rule30.TagRelay.Apex.Bank.Residue
