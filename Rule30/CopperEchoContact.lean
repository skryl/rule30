import Rule30.CopperEchoResult

/-! The later pin veto is exactly one flip on an ordinary row. All earlier low markers cross the front with a silent station, however many were requested. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
open Track (Fixture)
variable (p : Program) (w : Word) (a : Bool) (n : Nat)
theorem single (s : Dart.Socket) (u v d : Bool) (k : Nat) :
    s.trial u v d v (s.time+k)=run (s.takeoff u v d) k := by
  have h : s.project u v d v=s.nearing u v d := by
    rw [s.changed,Dart.sameContact]
    funext i
    rw [Dart.Socket.nearing,s.departureAt,Copper.translate,Copper.place]
    rfl
  rw [Dart.Socket.trial,if_neg (by omega),h]
  split
  · rw [Nat.add_sub_cancel_left]
  rename_i r
  rw [Dart.Socket.nearing,←run_add]
  unfold Dart.Socket.contact at *
  rw [show Dart.flight (s.g u)+(s.time+k-(s.time+Dart.flight (s.g u)))=k by omega]

theorem oneEdit :
    let z := rig p w false n
    let i := z.sender.tap (z.send+1)+↑z.tick
    let x := run z.seed z.tick
    x i=false ∧ (∀ t, ¬hit (run (Copper.flip x i) t) 0) := by
  let z := rig p w false n
  have a : z.sender.tap (z.send+1)+↑z.tick=z.layout.upper false := z.ranks.1
  have f : run z.seed z.tick (z.layout.upper false)=false := (z.layout.pins false true).1
  have q : Copper.flip (run z.seed z.tick) (z.layout.upper false)=
      z.layout.takeoff false true true := by
    funext j
    rw [Copper.flip,Dart.Socket.takeoff,Dart.put,←z.layout.installed]
    split
    · subst j;rw [f];rfl
    rfl
  dsimp only
  rw [a,q]
  refine ⟨f,?_⟩
  intro t
  rw [←single]
  exact z.layout.blocked _ _ _

theorem prior (i : Nat) (l : i≤n) :
    let z := rig p w false n
    let k := index p w (i+1)
    Flag.front (current p w false k).tape ∧
      z.time (k+3)<z.tick ∧ ∀ t≤z.time (k+3),¬hit (run z.seed t) 0 := by
  let z := rig p w false n
  have m : ∀j, i≤j → index p w (i+1)≤index p w (j+1) := by
    intro j h
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      change index p w (i+1)≤index p w (j+1+1)
      have := distinct p w (j+1)
      omega
  have d : z.time (index p w (i+1)+3)<z.tick := by
    apply z.rising
    · change index p w (i+1)+3<(rig p w false n).send
      rw [next,tryAt]
      have := m n l
      have := distinct p w (n+1)
      omega
    exact liveAll p w false _
  have f : z.tick≤z.date := by
    change z.tick≤z.tick+z.delay+(Dart.latency (z.layout.g z.a)+129*z.links)
    omega
  exact ⟨low p w i,d,fun _ u => (first p w n).1.2 _
    (Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le d f))⟩

theorem noFalse (j t : Nat) :
    let z := rig p w true n
    ¬Queue.Tower.Sentry.Canal.Pulse (run z.seed t) (41*↑j) := by
  dsimp only
  intro h
  have y := (h.arrival j).1.1
  rw [Int.sub_self,←run_add] at y
  exact (quiet p w n).1 _ y

end Rule30.Copper.Echo
