import Rule30.BobbinLogicTailRoute

/-! Connect the triple dispatcher and the active divider at both ends.
The shared controls print at cursors one and three on the two data
routes. The end route can adjust those seven phases independently. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

def service (m : Mode) : Tape := [1] ++ Triple.rest m

theorem path (m : Mode) : Triple.path m = Triple.first m ++ service m :=
  List.append_assoc _ _ _

def prepare : Tape := [1,3,3,1,1,3,3,3,1,1,1,3,3,3,3,1,1,1,1,3,3,3,1,3,3,3,1,3,1,3,1,1,3,3,3,1,3,3,3,3,1,3,3,3,1,1,3,3,3,3,1,3,3,3,1,3,3,3,1,3,3,1,1,1,3,3,3,1,1,3,3,3,1,1,1,3,3,3,3,1,1,3,3,3,1,1,3,3,3,1,3,3,3,3,1,1,1,3,3,3]
def returnPath : Tape := [3,3,1,1,1,3,1,1,1,3,3,3,1,3,1,3,3,1,3,3,3,3,1,3,1,1,1,3,3,3,1,1,3,3,1,3,3,3,1,1,1,3,1,3,3,3,3,1,3,3,1,1,1,3,3,3,3,1,1,3,1,1,1,3,3,3,3,1,3,3,3,1,3,1,3,3]

def bundle (w v : Tape) := w.flatMap (fun i => Triple.shared (i==3)) ++ v.flatMap Triple.terminal
def normalize (w : Tape) := w.flatMap fun i => [if i==3 then (3:Digit) else 1]

theorem pair (b : Bool) (w v : Tape) :
    Sends (Triple.first (some b)) (bundle w v) (Triple.first (some b)) (normalize w) := by
  have a := Race.encode (f:=fun d => Triple.shared (d==3))
      (u:=fun d => [if d==3 then 3 else 1]) (fun d => Triple.data b (d==3)) w
  have q := a.join (Race.erased (Triple.passed b) v)
  rw [List.append_nil] at q
  exact q

theorem endOnly (w v : Tape) :
    Sends (Triple.first none) (bundle w v) (Triple.first none) v := by
  have a := Race.erased (f:=fun d => Triple.shared (d==3)) (fun d => Triple.erased (d==3)) w
  have q := a.join (Race.encode (u:=fun i => [i]) Triple.atEnd v)
  simpa [bundle] using q

def beginWith := bundle prepare (convert (prev none) (service none) [])
def endWith := bundle returnPath (convert (service none) (post none) [])

theorem before (m : Mode) :
    Sends (Triple.first m ++ prev m) beginWith (Triple.path m) [] := by
  rw [path]
  cases m with
  | none => exact (endOnly _ _).thenRun (realizes _ _ _ rfl)
  | some b =>
    have z : Sends (prev (some b)) (normalize prepare) (service (some b)) [] := by
      apply Reel.sound
      cases b <;> decide +kernel
    exact (pair b _ _).thenRun z

theorem after (m : Mode) :
    Sends (Triple.path m) endWith (Triple.first m ++ post m) [] := by
  rw [path]
  cases m with
  | none => exact (endOnly _ _).thenRun (realizes _ _ _ rfl)
  | some b =>
    have z : Sends (service (some b)) (normalize returnPath) (post (some b)) [] := by
      apply Reel.sound
      cases b <;> decide +kernel
    exact (pair b _ _).thenRun z

def left := launch ++ beginWith
def right := endWith ++ land
def source (m : Mode) (q : Nat) := early m ++ idle q ++ finish m
def sink (m : Mode) (q : Nat) := late m ++ idle q ++ finish m ++ [3]

theorem joinLeft (m : Mode) (q : Nat) :
    Sends (output m q) left (Triple.path m ++ source m q) [] := by
  have u := (opened m).join ((before m).thenRun (Sends.empty (early m)))
  have k := (u.thenRun (Sends.empty (idle q))).thenRun (Sends.empty (finish m))
  simpa only [output,left,source,List.append_assoc,List.append_nil] using k

theorem joinRight (m : Mode) (q : Nat) :
    Sends (Triple.path m ++ sink m q) right (exit m q) [] := by
  have u := ((after m).thenRun (Sends.empty (late m))).join (final m)
  have k := ((u.thenRun (Sends.empty (idle q))).thenRun (Sends.empty (finish m))).thenRun
    (Sends.empty [3])
  simpa only [right,sink,exit,List.append_assoc,List.append_nil] using k

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
