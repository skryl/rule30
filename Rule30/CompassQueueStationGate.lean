import Rule30.CompassQueueStation

/-!
The prepared left rail has lost all dependence on the payload by
the capture tick. At that instant changing just the actual sampled
cell reverses the future decision. The comparison is diagnostic.
The unedited physical runs need no intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station
open Ruler (frame)
open Pulse (Word)
open CTS (Program)
open Watched.Control.Motion.Vault hiding frame
open Watched.Control (Code build)
open Watched.Control.FeedRail (moved)
open Watched (alarm)

def line (n : Nat) := Watched.Control.Motion.compile (probe n).cmd (probe n).back

theorem meet (n x : Nat) :
    frame (armed n x) n=Watched.Control.FeedRail.shift (probe n).startAt
      (build (line n) (Ray.walk x n)) := by
  funext i
  rw [armed,Ray.Probe.initialAt,frame,moved,Watched.Control.FeedRail.shift,
    Watched.Control.FeedRail.shift,show i+↑n-↑(probe n).startAt=i-↑(probe n).startAt+↑n by omega]
  exact congrFun (Ray.across x n (line n)) _

theorem neutral (n x y : Nat) (i : Int) (a : i<start n+↑n) :
    run (armed n x) n i=run (armed n y) n i := by
  have e : frame (armed n x) n (i-↑n)=frame (armed n y) n (i-↑n) := by
    rw [meet,meet,Watched.Control.FeedRail.shift,Watched.Control.FeedRail.shift]
    rw [start] at a
    rw [build,build,if_pos (by omega),if_pos (by omega)]
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem flip (x n i : Nat) :
    (Ray.walk (x ^^^ 1) n).testBit i=
      if i=0 then !(Ray.walk x n).testBit i else (Ray.walk x n).testBit i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [Ray.walk,Nat.testBit_xor]
    | succ i => rw [Ray.walk,Ray.walk,Nat.testBit_xor];simp [Nat.testBit_succ]
  | succ n ih =>
    rw [Ray.walk,Ray.walk,Ray.hop_bit,Ray.hop_bit,ih,ih,ih,if_neg (by omega : i+1≠0),
      if_neg (by omega : i+2≠0)]
    split
    · exact (show ∀ a b c, localRule (!a) b c=(!localRule a b c) by decide) _ _ _
    rfl

theorem change (n x : Nat) (i : Int) :
    run (armed n (x ^^^ 1)) n i =
      if i=start n+↑n then !(run (armed n x) n i) else run (armed n x) n i := by
  by_cases a : i<start n+↑n
  · rw [if_neg (by omega),neutral n _ x _ a]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=start n+↑j+↑n := ⟨(i-start n-↑n).toNat,by omega⟩
  rw [cut,cut,flip]
  split <;> split <;> first | rfl | omega

theorem late (n : Nat) : n<due n := by
  unfold due probe Ray.Probe.ready Ray.Probe.elapsed Ray.reader
  dsimp
  omega

theorem forward (n x : Nat) (h : n%2=0) :
    alarm.eventually (run (armed n x) n) ↔ run (armed n x) n (start n+↑n)=true := by
  have b := guarded n x
  rw [phase _ _ h] at b
  rw [show start n+↑n=start n+↑(0:Nat)+↑n by omega,cut]
  cases e : (Ray.walk x n).testBit 0 <;> rw [e] at b
  · constructor
    · rintro ⟨t,g⟩
      exact False.elim (b ⟨n+t,by rwa [run_add]⟩)
    intro bad;contradiction
  refine ⟨fun _ => rfl,fun _ => ⟨due n-n,?_⟩⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (late _))]
  exact b.1

theorem causal (n x : Nat) (h : n%2=0) :
    alarm.eventually (run (armed n (x ^^^ 1)) n) ↔
    ¬alarm.eventually (run (armed n x) n) := by
  rw [forward _ _ h,forward _ _ h,change,if_pos rfl]
  exact (show ∀ b : Bool, (!b)=true ↔ ¬b=true by decide) _

def host (p : Program) (w : Code Word) (r : Code Int) (n : Code Nat) : Encoding :=
  Watched.Control.FeedRail.encoding
    (fun v => (probe (n v)).origin [])
    (fun v => (probe (n v)).length [])
    (fun v => (probe (n v)).control [] (suffix p (w v) (r v)))
    (fun v => suffix p (w v) (r v))

theorem prepared (p : Program) (w : Code Word) (r : Code Int) (n : Code Nat) (v : Word) :
    (host p w r n).row v=splice p (w v) (r v) (n v) := by
  have b := Ray.Probe.encoded (fun u => probe (n u)) (fun _ => [])
    (fun u => suffix p (w u) (r u)) v rfl
  have h := (probe (n v)).begins (a:=[]) (x:=suffix p (w v) (r v)) rfl
  exact b.trans h

end Rule30.Rotor.Front.Pair.Compass.Queue.Station
