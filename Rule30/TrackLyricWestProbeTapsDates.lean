import Rule30.TrackLyricWestProbeTapsCommand

/-! Both next boundaries have the same residue. A fixed-size
ordinal selects the start cue or the final tag. The ordinal bound
depends only on the installed program. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 1650

variable {p : CTS.Program} {P w v : Word} {m s t k u : Nat} {a : Bool} {z : Cache}

def factor (p : CTS.Program) (last : Bool) := if last then cap p else cap p/4
def limit (p : CTS.Program) := cap p+width p
def ordinal (b : Buffer p) (last : Bool) : Fin (limit p) :=
  ⟨factor p last+b.val-5,by
    have u := b.isLt
    unfold limit factor
    split <;> omega⟩
def target (p : CTS.Program) (w : Word) (k t : Nat) (last : Bool) :=
  date p w k t-(if last then 0 else interval p w.length k)

theorem ample (P : Word) :
    let p := table P
    64≤cap p ∧ 4*(cap p/4)=cap p := by
  have a : 12≤capacity (table P) := Sync.room (table P) 0 true
  have u : 2≤stride (table P) := by unfold stride;omega
  have l := Nat.pow_le_pow_right (by decide : 0<8) u
  have d : 4 ∣ cap (table P) := by
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stride (table P)≠0)
    unfold cap
    rw [e,Nat.pow_succ']
    exact ⟨2*8^n,by omega⟩
  exact ⟨l,Nat.mul_div_cancel' d⟩

theorem plenty (P : Word) (last : Bool) : 5≤factor (table P) last := by
  have := (ample P).1
  unfold factor;split <;> omega

theorem pick (y : Visit (table P) s m) (last : Bool) (u : Nat) :
    let A := 2^(m+1)
    let b := buffer y.card s m (m+1)
    (4*A+u=(4+(ordinal b last).val)*A+y.delta%A) ↔
      4*A+u+A=factor (table P) last*A+y.delta := by
  have h : 4+(ordinal (buffer y.card s m (m+1)) last).val+1=
      factor (table P) last+y.delta/2^(m+1) := by
    have := plenty P last
    dsimp only [ordinal]
    rw [surplus y];generalize y.delta/2^(m+1)=n;omega
  dsimp only
  have g := congrArg (fun n => n*2^(m+1)) h
  dsimp only at g
  rw [Nat.succ_mul,Nat.add_mul (factor (table P) last)] at g
  have v := Nat.div_add_mod y.delta (2^(m+1))
  rw [Nat.mul_comm (2^(m+1))] at v
  omega

theorem convert (P w : Word) (k t u d : Nat) (last : Bool) :
    let p := table P
    let A := epoch p w.length k
    4*A+u+A=factor p last*A+d ↔
      date p w k t+4*A+u=target p w (k+1) (t+d) last := by
  have g : epoch (table P) w.length (k+1)=
      cap (table P)*epoch (table P) w.length k := by rw [Sync.next,Nat.mul_comm];rfl
  have q := congrArg (fun n => n*epoch (table P) w.length k) (ample P).2
  dsimp only at q
  rw [Nat.mul_assoc] at q
  have z := span (table P) w.length (k+1)
  dsimp only [date,target,factor]
  cases last <;> simp only [Bool.false_eq_true,if_false,if_true,interval] <;> omega

theorem promised (o : opening (table P) w k t)
    (i : 0<k) (l : large (table P) w k) (e : line (table P) w k=a::v)
    (last : Bool) (u : Nat)
    (h : stored z (levelAt (table P) w.length k) (visit o i l e).delta
      (ageAt (table P) w k t+2*site (levelAt (table P) w.length k))) :
    let p := table P
    let m := levelAt p w.length k
    let y := visit o i l e
    let b := buffer y.card (ageAt p w k t) m (m+1)
    let A := epoch p w.length k
    report (limit p) (readings z m) u (ordinal b last)=true ↔
      date p w k t+4*A+u=target p w (k+1) (t+period p*Queue.cost p (3*k) a v) last := by
  obtain ⟨c,d⟩ := travelBound o i l
  have g := (visit o i l e).late
  rw [←cycleLength] at d
  dsimp only
  have y := pick (visit o i l e) last u
  dsimp only at y
  rw [timed h (by omega) (by omega),y,cycleLength,actualDelay]
  exact convert ..

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
