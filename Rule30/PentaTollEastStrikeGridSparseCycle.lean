import Rule30.PentaTollEastStrikeGridSparse
import Rule30.PentaTollEastStrikeGridHeartbeat

/-! Sparse detector certificates also apply when the receiver starts
with a heartbeat and switches to permanent positive reporting. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Sparse
open HiddenTile
open ForwardLoom.B75
open Two.Feedback.Five (Held)
open Memory (stored)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

variable {x y : Row} {i : StrikePort.Digit} {q a : Bool}

theorem route {m : Filter.Lead} {front back : List Strike.Cmd} {v : Bool}
    (d : Strike.elapsed front=98296) (e : Strike.elapsed back=311336)
    (u : Filter.phase m i=0 ↔ v=true)
    (h : Held x (Filter.primary m (Strike.pack front (marker (Strike.pack back y))))
      (StrikePort.state i)) : Zone x v := by
  let z := Strike.pack back y
  have f : Filter.Loaded x (target (Strike.pack front (marker z))) m i := h
  have g : Memory.Launch x (Strike.pack front (marker z)) (Filter.phase m i) :=
    ⟨by decide,f.launch⟩
  have r := (Memory.train (cs:=front) (y:=marker z) g).2
  have b := train (cs:=front) (y:=marker z) g
  rw [d,u] at b
  rw [d] at r
  have c := train (cs:=back) (y:=y) (Memory.second (y:=z) r)
  rw [e,←run_add] at c
  exact ⟨b,_,c⟩

theorem memoryPath (c : Memory.Command)
    (h : Held x (Memory.path c y) (StrikePort.state i)) : Zone x (Memory.emit c i) :=
  route (y:=y) (Memory.duration c).1 (Memory.duration c).2 (Memory.layout c i).2.1 h

theorem invertedPath (m : Filter.Mask)
    (h : Held x (Heartbeat.path m y) (StrikePort.state i)) : Zone x (Filter.accepts m i) := by
  have u : Filter.phase (Filter.ordinary m) i=0 ↔ Filter.accepts m i=true := by
    rw [(Filter.normal _ _).2]
    exact (Memory.echoes _).1
  exact route (y:=y) Heartbeat.durations.1 Heartbeat.durations.2 u h

theorem pairedCycle (h : Held x (Paired.load a y) (stored q)) :
    let v := Paired.update a q (run x 69108 168) (run x 69116 165)
    Zone (run x 69537) v := by
  cases a
  · have r := EastLatch.returned (y:=Memory.path (EastLatch.command false) (finish y)) h
    have b := memoryPath (y:=finish y) (EastLatch.command false) r
    rw [(EastLatch.layout _ _ _).2.2.1] at b
    rw [show EastLatch.value false q (run x 69108 168)=q by cases q <;> rfl] at b
    exact b
  let v := Paired.value q (run x 69108 168) (run x 69116 165)
  have r := Paired.returned (y:=Memory.path (5,8) (finish y)) h
  rw [(Paired.layout v).1] at r
  have b := memoryPath (y:=finish y) (5,8) r
  rw [(Paired.layout v).2.2.1] at b
  exact b

theorem heartbeatCycle (h : Held x (Heartbeat.load a y) (stored q)) :
    let v := Paired.update a q (run x 69108 168) (run x 69116 165)
    Zone (run x 69537) (!v) := by
  cases a
  · have r := EastLatch.returned (y:=Heartbeat.path 5 (finish y)) h
    have b := invertedPath (y:=finish y) 5 r
    have z : ∀u w,Filter.accepts 5 (EastLatch.digit u w)=(!u) := by decide +kernel
    rw [z] at b
    exact b
  let v := Paired.value q (run x 69108 168) (run x 69116 165)
  have r := Paired.returned (y:=Heartbeat.path 7 (finish y)) h
  rw [(Paired.layout v).1] at r
  have b := invertedPath (y:=finish y) 7 r
  have z : ∀u,Filter.accepts 7 (Paired.digit u)=(!u) := by decide +kernel
  rw [z] at b
  exact b

theorem paired (u : List Bool) (t : Nat) :
    probe (Paired.install.row u) t ↔ single (Paired.install.row u) t := by
  refine equivalent ?_ (Paired.profile u) t
  intro k
  dsimp only
  rw [Paired.saved,run_add,run_add,run_add]
  exact pairedCycle (Paired.slot u k)

theorem heartbeat (u : List Bool) (t : Nat) :
    probe (Heartbeat.install.row u) t ↔ single (Heartbeat.install.row u) t := by
  refine equivalent ?_ (Heartbeat.profile u) t
  intro k
  dsimp only
  rw [Paired.saved,run_add,run_add,run_add]
  exact heartbeatCycle (Heartbeat.slot u k)

end Rule30.Penta.Toll.East.StrikeGrid.Sparse
