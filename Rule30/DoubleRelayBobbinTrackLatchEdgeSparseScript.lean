import Rule30.DoubleRelayBobbinTrackLatchEdgeSparseRecover
import Rule30.DoubleRelayBobbinTrackLatchEdgeBudgetScript

/-! Four high-only Walker pulses per cycle. At least eight retained
between losses suffice, with no bound on the number of losses. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
open Budget (heard Match)
set_option Elab.async false

open HiddenTile.Ivy.Fifo (Word)
open Bell (Adj)
variable {p v : Word} {H : Prop} {lit : Bool} {g : Nat → Bool}
    {d start i spacing : Nat}

theorem bridge (s : iterateSource CTS.next (initial p v) i=seed p) :
    Adj (initial p v) (i+34) (i+40) ∧ Adj (initial p v) (i+40) (i+50) ∧
      Adj (initial p v) (i+50) (i+60) := by
  have fire (k : Nat) : High (initial p v) (i+k) ↔
      k%40=0 ∨ k%40=10 ∨ k%40=20 ∨ k%40=34 := by
    rw [High,Code.plus,s,←high_iff p]; rfl
  refine ⟨⟨(fire 34).mpr (by decide),(fire 40).mpr (by decide),by omega,?_⟩,
    ⟨(fire 40).mpr (by decide),(fire 50).mpr (by decide),by omega,?_⟩,
    ⟨(fire 50).mpr (by decide),(fire 60).mpr (by decide),by omega,?_⟩⟩
  all_goals
    intro k a b
    rw [show k=i+(k-i) by omega,fire]
    omega

theorem cycles (u : Duo.Tuned p) (h : Emitter p v H)
    (s : iterateSource CTS.next (initial p v) i=seed p) (lit : Bool) (d : Nat) :
    Cycle lit (Duo.pulses p v lit d) (fun j => Duo.mark p v lit d (i+40*j+20))
      (fun j => Duo.mark p v lit d (i+40*j+34)) := by
  have later (j : Nat) : iterateSource CTS.next (initial p v) (i+40*j)=seed p := by
    rw [Code.plus,s,Latch.cycle]
  refine ⟨fun j => Budget.cycle u h (later j) lit d,?_⟩
  intro j
  obtain ⟨x,y,z⟩ := bridge (later j)
  rw [show i+40*(j+1)+20=i+40*j+60 by omega]
  exact ⟨_,_,(Duo.heard h lit d _ _).mpr x,(Duo.heard h lit d _ _).mpr y,
    (Duo.heard h lit d _ _).mpr z⟩

theorem deadline (u : Duo.Tuned p) (h : Emitter p v H)
    (feed : Feed (Duo.pulses p v lit d) g start spacing) (space : 8≤spacing)
    (s : iterateSource CTS.next (initial p v) i=seed p)
    (first : start≤Duo.mark p v lit d (i+20)) :
    ∀t,Duo.mark p v lit d (i+234)<t → alarm lit g t=true := by
  exact fun _ l => (cycles u h s lit d).complete feed space first l

theorem equivalent (u : Duo.Tuned p) (h : Emitter p v H) (last : ¬H → Last p v)
    (feed : Feed (Duo.pulses p v lit d) g start spacing)
    (space : 8≤spacing) (bound : Nat) :
    (∃i,bound≤i ∧ ∀m,i≤m → alarm lit g m=true) ↔ H := by
  constructor
  · rintro ⟨i,_,r⟩
    exact Duo.sound u h last (feed.sound (by omega) (r _ (Nat.le_refl _)))
  intro halt
  obtain ⟨j,r⟩ := h.stable halt
  have l := (r start).1
  have first : start≤Duo.mark p v lit d (j+40*start+20) :=
    Nat.le_trans (by omega) (Duo.tick_bound h lit d _)
  exact ⟨bound+Duo.mark p v lit d (j+40*start+234)+1,by omega,
    fun _ e => deadline u h feed space l first _ (by omega)⟩


end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse


namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
set_option Elab.async false

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    {lit : Bool} {g : Nat → Bool} {d start spacing : Nat}

theorem sparse_safe (p : Sparse.Feed (Duo.pulses P (word q s) lit d) g start spacing)
    (space : 5≤spacing) (t : Nat) (h : Sparse.alarm lit g t=true) :
    Halts (Two.step q) (Two.stopped q) s :=
  (pair q s lit d).mp (p.sound space h)

theorem sparse (p : Sparse.Feed (Duo.pulses P (word q s) lit d) g start spacing)
    (space : 8≤spacing) (bound : Nat) :
    (∃i,bound≤i ∧ ∀m,i≤m → Sparse.alarm lit g m=true) ↔ Halts (Two.step q) (Two.stopped q) s :=
  Sparse.equivalent tuned (correct q s) (last q s) p space bound

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
