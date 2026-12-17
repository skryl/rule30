import Rule30.TrackLyricWestProbeTapsFollow

/-! Every real opening advances the same initialized circuit.
No address, age, visit count or target interval enters the update
after the first tag. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1750

def marked {p : CTS.Program} (b : Ferry.Chain) (d : Line p) (w : Word) (r : Round) :=
  atTag b d (trace p w) w.length r.last r.size

variable {p : CTS.Program} {P w v u : Word} {a : Bool}
  {k t : Nat} {r : Round} {b : Ferry.Chain}

theorem initialRound (b : Ferry.Chain) (d : Line p)
    (o : opening p w 1 (Clock.boot p w.length)) (l : large p w 1) :
    marked b d w (Relay.origin p w.length) := by
  rw [Relay.initial o]
  exact primed b d _ (Sync.ample o (by decide) l).1 (duration ..) rfl rfl

private theorem navigate {d : Line p} {f : Nat → Pair} {N T D U W A : Nat}
    (start : atTag b d f N T D) (late : T+4*A<U-W) (pos : 0<W)
    (quiet : ∀i,test (feed f T D) D (D+i)=false)
    (signals : ∀(y : Line p) (v : Ferry.Chain) (S : Nat),4*A≤S →
      ∀(last : Bool) (i : Nat),
      emit (driver y v (feed f T D) D S i) last=true ↔ T+i=U-(if last then 0 else W)) :
    atTag b d f N U W := by
  obtain ⟨v,y,e⟩ := start
  let S := U-W-T
  have u : T+S+W=U := by unfold S;omega
  have q := signals y v S (by unfold S;omega)
  have h : process b d f N T=waiting v y (feed f T D) D S 0 := e
  rw [←u]
  apply nextTag h (by omega) pos quiet
  · intro i;rw [q,if_neg (by decide)];omega
  intro i;rw [q,if_pos rfl];omega

theorem propagate {d : Line (table P)} (o : opening (table P) w k t)
    (i : 0<k) (l : large (table P) w k) (e : line (table P) w k=a::u)
    (z : marked b d w (Relay.target (table P) w k t)) :
    marked b d w (Relay.target (table P) w (k+1)
      (t+period (table P)*Queue.cost (table P) (3*k) a u)) := by
  let V := t+period (table P)*Queue.cost (table P) (3*k) a u
  have y := overdue o i false V
  dsimp only [target,Bool.false_eq_true,if_false] at y
  have h := (physical o i l).2.1
  have h' : line (table P) w k≠[] := fun q => List.cons_ne_nil _ _ (e.symm.trans q)
  apply navigate (U:=date (table P) w (k+1) V)
    (W:=interval (table P) w.length (k+1)) (A:=epoch (table P) w.length k)
    z y (duration _ _ _)
  · intro j
    exact Bool.eq_false_iff.mpr (fun q => h' (((h _).mp q).2))
  intro y v S f m u
  exact retained o i l e y v f m u

theorem tracked (b : Ferry.Chain) (d : Line (table P))
    (h : Reach (table P) (trace (table P) (true::v)) (true::v).length r) :
    marked b d (true::v) r := by
  induction h with
  | first => exact initialRound b d (Clock.start P v).1 (opensWide P v)
  | more p e ih =>
    obtain ⟨k,t,i,o,rfl⟩ := onlyVisits p
    cases g : line (table P) (true::v) k with
    | nil =>
      rw [(answer o i (every o i).2.1).mpr g] at e
      contradiction
    | cons a u =>
      rw [(continues o i g).2]
      exact propagate o i (every o i).2.1 g ih

theorem commanded (b : Ferry.Chain) (d : Line (table P))
    (o : opening (table P) (true::v) k t) (i : 0<k) :
    let p := table P
    let w := true::v
    atTag b d (trace p w) w.length (date p w k t) (interval p w.length k) :=
  tracked b d (allVisits o i)

theorem lastVisit (b : Ferry.Chain) (d : Line (table P))
    (o : opening (table P) (true::v) k t) (e : line (table P) (true::v) k=[]) :
    let p := table P
    let w := true::v
    ring b d (trace p w) w.length (date p w k t+lag (interval p w.length k)) := by
  have i : 0<k := Empty.beforeEnd (j:=0) (by change true::v≠[];simp) e
  let p := table P
  let w := true::v
  let D := interval p w.length k
  let T := date p w k t
  obtain ⟨c,y,z⟩ := commanded b d o i
  have h : process b d (trace p w) w.length T=
      waiting c y (feed (trace p w) T D) D (lag D) 0 := z
  have l : 0<lag D ∧ lag D<4*epoch p w.length k := by
    have := Nat.two_pow_pos (depth p w.length k)
    unfold lag D interval
    rw [span]
    omega
  have r := (physical o i (every o i).2.1).2.1
  apply accepted h l.1
  · intro j
    dsimp only [D,T,p,w]
    rw [r,e]
    simp
  intro j _ a
  exact beforeArm y c _ _ _ (Nat.le_of_lt a) (Nat.lt_trans a l.2) _

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
