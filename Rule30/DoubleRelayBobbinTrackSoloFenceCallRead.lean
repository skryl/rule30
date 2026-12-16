import Rule30.DoubleRelayBobbinTrackSoloFenceCallMark

/-! Every decision visits a single physical pin one tick after the end of
its three-low announcement. The listener needs no stage or launch clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {s : Job} {p : Stage s} {x : Row}

def read (x : Row) (t : Nat) := alarm x t ∧ run x (t+3) 16=false

theorem Fits.opened (h : Fits p x) :
    Wire.Open (run x p.tick) (11+↑p.hops) (p.hops-5) := by
  intro j l
  have a := p.room
  have b := room p
  have g := p.ready.2.low j (by omega)
  rw [a.2,←run_add] at g
  rw [←run_add]
  exact (light_cone (fun _ m _ => h.1 _ (by omega))).symm.trans g

theorem Fits.launched (h : Fits p x) :
    run x p.tick (11+↑p.hops)=heads s.source s.payload p.rank := by
  have a := p.room
  have b := room p
  exact (light_cone (fun _ m _ => h.1 _ (by omega))).symm.trans p.ready.launched

theorem Fits.toggle (h : Fits p x) (b : Bool) :
    run (Wire.set (run x p.tick) (11+↑p.hops) b) (p.hops-5) 16=(!b) := by
  have q := room p
  exact transmission (by omega) p.room.2 q.2.2.1 h.opened h.2.1 b

theorem Fits.output (h : Fits p x) : run x (date p) 16=(!heads s.source s.payload p.rank) := by
  have q := h.toggle (run x p.tick (11+↑p.hops))
  rw [Wire.same,←run_add,←(room p).2.2.2,h.launched] at q
  exact q

theorem Fits.early (h : Fits p x) {t : Nat} (l : p.beginAt≤t) (a : t+2≤base p) :
    ¬alarm x t := by
  have g := room p
  have q := p.room
  by_cases u : t+2<base p
  · intro v
    apply p.ready.before l (t:=t) (by unfold base at u;omega)
    rw [alarm,h.1.sample (show t<base p by omega),
      h.1.sample (show t+1<base p by omega),h.1.sample u]
    exact v
  intro v
  have e := p.ready.2.quiet (d:=t) (by omega) (by omega) (by omega)
  rw [h.1.sample (by omega)] at e
  exact Bool.noConfusion (v.1.symm.trans e)

theorem Fits.announced (h : Fits p x) :
    alarm x (base p+2) := by
  have z (j : Nat) (l : 2≤j) (r : j≤4) : run x (base p+j) 11=false := by
    rw [h.2.2 _ (by omega) (by unfold date;omega),decide_eq_false (by omega)]
  exact ⟨z 2 (by decide) (by decide),z 3 (by decide) (by decide),z 4 (by decide) (by decide)⟩

theorem Fits.classified (h : Fits p x) {t : Nat} (l : p.beginAt≤t)
    (r : t<date p) (guard : run x (date p) 11=true) :
    alarm x t ↔ t+3=date p := by
  have hi : run x (base p+1) 11=true :=
    (h.2.2 _ (by omega) (by unfold date;omega)).trans (decide_eq_true rfl)
  unfold date at r guard ⊢
  by_cases eq : t=base p+2
  · subst t
    exact iff_of_true h.announced rfl
  apply iff_of_false _ (by omega)
  intro v
  by_cases a : t+2≤base p
  · exact h.early l a v
  rcases (show t+2=base p+1 ∨ t+1=base p+1 ∨ t=base p+1 ∨
      t+2=base p+5 ∨ t+1=base p+5 by omega) with e|e|e|e|e
  · exact Bool.noConfusion (v.2.2.symm.trans (e ▸ hi))
  · exact Bool.noConfusion (v.2.1.symm.trans (e ▸ hi))
  · exact Bool.noConfusion (v.1.symm.trans (e ▸ hi))
  · exact Bool.noConfusion (v.2.2.symm.trans (e ▸ guard))
  · exact Bool.noConfusion (v.2.1.symm.trans (e ▸ guard))

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
