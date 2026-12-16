import Rule30.DoubleRelayBobbinTrackLatchDuoShutterAlarm

/-! Mount using the strict past of two right-moving rays, a permit
and a date. The gate needs no knowledge of the last payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
set_option Elab.async false

variable (x : Row) (t : Nat) (a : Int) (u : Bool)

def west := Quiet.Dock.west t (Beam.past x t a) (a-1) (fun i => mask u false (i-a))
def mount : Row := fun i => if i<a-↑t then west x t a u i else x i
def target : Row := fun i => if i<a then mask u false (i-a) else run x t i

theorem common {y : Row} (q : Beam.past x t a=Beam.past y t a) (i : Int) (l : i<a-↑t) :
    mount x t a u i=mount y t a u i := by
  rw [mount,mount,if_pos l,if_pos l,west,west,q]

theorem keep (s : Nat) (i : Int) (l : a-↑t+↑s≤i) :
    run (mount x t a u) s i=run x s i :=
  light_cone (fun _ q _ => if_neg (by omega))

theorem at_gate : run (mount x t a u) t=target x t a u := by
  obtain ⟨h,g⟩ := restore (x:=x) (t:=t) (r:=a-1) (y:=target x t a u)
    (fun i l=>if_neg (by omega))
  have e : mount x t a u=repair x t (a-1) (target x t a u) := by
    funext i
    rw [mount]
    split
    next l =>
      apply Quiet.Dock.solve
      · intro j p
        change _=run (repair x t (a-1) (target x t a u)) t j
        rw [h,target,if_pos (by omega)]
      · intro s
        dsimp only [Beam.past]
        rw [Int.sub_add_cancel]
        exact Prod.ext (g s.val (by omega) (a-↑t+↑s.val) (by omega)).symm
          (g s.val (by omega) (a-↑t+↑s.val+1) (by omega)).symm
      omega
    next l => exact (g 0 (by omega) _ (by omega)).symm
  rw [e,h]

variable {x t a} {b : Bool} {r : Nat}

theorem loaded (h : Quiet.Beam x t a b r) (z : 5≤r) :
    Pin (run (mount x t a u) t) a u b := by
  rw [at_gate]
  intro i l
  rw [target,mask,mask]
  rcases Int.lt_trichotomy i a with q|rfl|q
  · rw [if_pos q,if_neg (show i-a≠0 by omega)]
    rw [if_neg (show i-a≠0 by omega)]
  · rw [if_neg (Int.lt_irrefl _),h.1,Int.sub_self];rfl
  rw [if_neg (by omega),h.2 i q (by omega),
    if_neg (show ¬i-a< -2 by omega),if_neg (show i-a≠ -2 by omega),
    if_neg (show i-a≠0 by omega)]

variable {u}

theorem Pin.flip_payload (h : Pin (run x t) a u b) :
    Pin (Quiet.Beam.veto x t a) a u (!b) := by
  intro i l
  rw [Quiet.Beam.veto,h _ l]
  by_cases q : i=a
  · subst i;rw [if_pos rfl,Int.sub_self];rfl
  simp only [if_neg q,mask,if_neg (show i-a≠0 by omega)]

theorem Pin.flip_permit (h : Pin (run x t) a u b) :
    Pin (Quiet.Beam.veto x t (a-2)) a (!u) b := by
  intro i l
  rw [Quiet.Beam.veto,h _ l]
  by_cases q : i=a-2
  · subst i;rw [if_pos rfl,show a-2-a= -2 by omega];rfl
  simp only [if_neg q,mask,if_neg (show i-a≠ -2 by omega)]

theorem interventions (f : Aligned t a) (h : Pin (run x t) a u b) :
    Verdict x (due t a) (u && b) ∧
    Verdict (Quiet.Beam.veto x t a) (due 0 a) (u && !b) ∧
    Verdict (Quiet.Beam.veto x t (a-2)) (due 0 a) (!u && b) :=
  ⟨verdict f h,restart f h.flip_payload,restart f h.flip_permit⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
