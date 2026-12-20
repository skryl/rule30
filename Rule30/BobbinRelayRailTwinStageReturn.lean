import Rule30.BobbinRelayRailTwinStageZero
import Rule30.BobbinRelayRailTwinStageTurnRun
import Rule30.BobbinRelayRailFifteenBranchPickFlipResetOrder

/-!
Return the live zero result to the original counter format. At tick 13
the result has a program-only baseline. Removing that baseline is an
inverse-scan operation, kept separate from the ordinary forward theorem.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero
open RingScan Carry Shadow.Control Counter
open Turn (endMark back)

set_option Elab.async false
set_option maxHeartbeats 3000000

def span (k j : Nat) := 44+2932*k+1254+3493*j
def feed (a : Bool) (k j : Nat) (s : Tape) := stock a (Turn.program k (Turn.supply j s))
def baseline (k j : Nat) := back false k j
def cost (k j : Nat) := 15*baseline k j-13
def plateIn (a : Bool) (k j : Nat) (s : Tape) :=
  feed a k j (fillTrace (Flip.Reset.pulses (baseline k j)) s)
def result (k i : Nat) := if i=0 then k else 0

variable {x s : Tape} {n i k j : Nat} {a : Bool}

theorem run (h : At x n (Short.line i)) (e : drop x n=feed a k j s) :
    Pair (steps x 13) (n+span k j) (Turn.lead a) endMark (Turn.front a k j) (back (i==0) k j) ∧
    drop (steps x 13) (n+span k j)=s := by
  obtain ⟨p,u⟩ := execute k (s:=Rec.concat Turn.enter 1254 (Turn.supply j s)) (a:=a) h e
  obtain ⟨w,d⟩ := unpack u
  have v := Turn.move (by omega) p w
  have f := iterate (k:=j) (s:=s) (w:=Turn.after) (l:=3493) (p:=Turn.speed a) (q:=30)
    (fun hn t z => Turn.next hn t z) (by omega) v d
  rw [show n+span k j=n+44+2932*k+1254+3493*j by unfold span;omega]
  exact f

theorem trim (h : At x n (train pulse endMark i)) : At x n (Flip.line true i) := by
  induction i generalizing x with
  | zero => exact (At.take (a:=Flip.mark true) (b:=endMark.drop 15) h).1
  | succ i ih =>
    obtain ⟨u,t⟩ := At.take (a:=pulse) (b:=train pulse endMark i) h
    exact u.extend (ih t)

theorem amount (i k j : Nat) : back (i==0) k j=result k i+baseline k j := by
  by_cases u : i=0
  · subst i;simp [back,rate,result,baseline];omega
  rw [beq_eq_false_iff_ne.mpr u];simp [u,result,baseline]

theorem ordinary (h : At x n (Short.line i)) (e : drop x n=feed a k j s) :
    At (steps x 13) (n+span k j) (Flip.line true (result k i+baseline k j)) ∧
    drop (steps x 13) (n+span k j)=s := by
  obtain ⟨p,d⟩ := run h e
  rw [←amount]
  exact ⟨trim p.backward,d⟩

theorem returnCounter (h : At x n (Short.line i)) (e : drop x n=plateIn a k j s) :
    At (passes x (cost k j)) (n+span k j) (Flip.line true (result k i)) ∧
    drop (passes x (cost k j)) (n+span k j)=s := by
  unfold plateIn at e
  obtain ⟨p,d⟩ := ordinary h e
  rw [Flip.Reset.includePulses] at p
  obtain ⟨u,v⟩ := At.take p
  unfold At at u
  rw [Flip.Reset.lengths] at u v
  have f := restore _ u d
  have q : 15*baseline k j=13+cost k j := by unfold cost baseline back;omega
  rw [q,passes_add,reverse_cancel] at v f
  exact ⟨v,f⟩

theorem close (h : At x n (Short.line i)) (e : drop x n=plateIn a k j s) :
    At (passes x (cost k j)) (n+span k j) (Short.line (result k i)) ∧
    drop (passes x (cost k j)) (n+span k j)=s := by
  obtain ⟨v,f⟩ := returnCounter h e
  rw [Flip.common] at v
  exact ⟨(At.take v).1,f⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero
