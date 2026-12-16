import Rule30.TrackLyricWestScale

/-! Every input row eventually contains every other tape, at all
sufficiently large phase-aligned head indices. The whole other run
follows on the original unedited orbit. Raw command dates undergo
one affine time change, including the terminal event. -/
namespace Rule30.TrackLyric.West.Shadow
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option maxRecDepth 1300

def offset (w : Word) (n : Nat) (v : Word) := scale n v-(Queue.body w+1)

variable {p : CTS.Program} {s n k m t q : Nat} {a : Bool} {u v w : Word}

theorem enough (l : w.length≤n) (v : Word) :
    offset w n v+(Queue.body w+1)=scale n v := by
  apply Nat.sub_add_cancel
  exact Nat.le_trans (Nat.le_trans (size w) (Nat.pow_le_pow_right (by decide) l))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem big (p : CTS.Program) (w : Word) (cut : Nat) :
    ∃n,p.size ∣ n ∧ w.length<n ∧ ∀v,cut<offset w n v := by
  let n := p.size*(cut+Queue.body w+w.length+1)
  have e : cut+Queue.body w+w.length+1≤n := Nat.le_mul_of_pos_left _ p.positive
  refine ⟨n,⟨_,rfl⟩,by omega,fun v => ?_⟩
  have b : n<8^n :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤8) _)
  have q : 8^n≤8^n*(Queue.body v+1) := Nat.le_mul_of_pos_right (8^n) (Nat.succ_pos (Queue.body v))
  unfold offset scale
  omega

theorem aligned (p : CTS.Program) (h : q+(Queue.body w+1)=scale n v) :
    frame ((Queue.code p).row w) (period p*q)=Queue.install p (3*n) v := by
  rw [Queue.encoded,Queue.install,Queue.install,Queue.Panel.deck,Queue.Panel.deck]
  change (Queue.panel p).after _ q=_
  rw [(Queue.panel p).clock,launch,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_comm,h]

theorem initial (p : CTS.Program) (l : w.length≤n) (v : Word) :
    frame ((Queue.code p).row w) (period p*offset w n v)=Queue.install p (3*n) v :=
  aligned p (enough l v)

theorem returns (p : CTS.Program) (w : Word) (cut : Nat) :
    ∃n,p.size ∣ n ∧ w.length<n ∧ ∀v,∃s,cut<s ∧
      frame ((Queue.code p).row w) s=Queue.install p (3*n) v ∧
      ∀m t,report p ((Queue.code p).row v) m t ↔
        report p (frame ((Queue.code p).row w) s) m (8^n*t) := by
  obtain ⟨n,h,l,d⟩ := big p w cut
  refine ⟨n,h,l,fun v => ⟨_,Nat.lt_of_lt_of_le (d v)
    (Nat.le_mul_of_pos_left _ (positive p)),initial p (Nat.le_of_lt l) v,fun m t => ?_⟩⟩
  rw [initial p (Nat.le_of_lt l)]
  exact scaled h v m t

theorem shifted (l : w.length≤n) (o : opening p v k t) :
    offset w (n+k) (line p v k)=offset w n v+8^n*(t/period p) := by
  have a := enough (show w.length≤n+k by omega) (line p v k)
  have b := enough l v
  have d := congrArg (fun i => 8^n*i) (measured o).2
  dsimp only at d
  rw [Nat.mul_add,scale,←Nat.mul_assoc,←Nat.pow_add] at d
  unfold scale at a b
  omega

theorem visit (l : w.length≤n) (o : opening p v k t) :
    frame ((Queue.code p).row w) (period p*offset w n v+8^n*t)=
      Queue.install p (3*(n+k)) (line p v k) := by
  have z : period p*(t/period p)=t := by
    have e := Nat.mod_add_div t (period p)
    rw [Clock.sync o,Nat.zero_add] at e
    exact e
  have r := initial p (show w.length≤n+k by omega) (line p v k)
  rw [shifted l o,Nat.mul_add,Nat.mul_left_comm (period p) (8^n),z] at r
  exact r

theorem command (ln : w.length≤n) (h : p.size ∣ n) (o : opening p v k t)
    (b : line p v k=a::u) :
    Queue.Event p.size (Queue.data p).length
      (frame ((Queue.code p).row w) (period p*offset w n v+8^n*t)) false
      (8^n*Queue.cost p (3*k) a u) := by
  rw [visit ln o,b,←cost h]
  exact (Queue.step ..).mpr ⟨rfl,rfl⟩

theorem complete (l : w.length≤n) (o : opening p v k t) (b : line p v k=[]) :
    Queue.Event p.size (Queue.data p).length
      (frame ((Queue.code p).row w) (period p*offset w n v+8^n*t)) true
      (8^n*Queue.skip (3*k) false) := by
  rw [visit l o,b,←skip]
  exact (Queue.last ..).mpr ⟨rfl,rfl⟩

end Rule30.TrackLyric.West.Shadow
