import Rule30.DoubleRelayBobbinTrackFlareEchoRecord
import Rule30.FlareBobbinElevenClock

/-! The two-bank Bobbin appointments become permanent indications on
the very same unmodified run. Two single-site diagnostics change the
first date but never remove the later sequence of reports. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Bobbin.Two (board init waits socket idOf)
open Bobbin.Two.Eleven (edit cut gateAfter)
open ForwardLoom.Bobbin.Fifo (Digit scan drains)
open Center.Reverse (word)
set_option Elab.async false

theorem banks (n : Nat) (q : Digit) (j : Bobbin.Two.Item) :
    (recurring (board n q j) ↔ drains (init q j)) ∧
    (drains (init q j) → Reports (run (board n q j)) (11*waits q j+84+26*n)) ∧
    (¬drains (init q j) → ∀t,clear (run (board n q j) t)) := by
  have h := (socket n q j).rest.ready.armed
  have e := fun b => record h (Bobbin.Two.spatial n q j b)
  refine ⟨⟨?_,fun b => (e b).recurrent⟩,e,fun b => silent h (Bobbin.Two.silent n q j b)⟩
  intro a
  exact Classical.byContradiction fun b => Bobbin.Two.silent n q j b ((result h).2.2.mp a)

theorem two (n : Nat) (w : List Bool) (b : w.count true≤2) :
    recurring ((Bobbin.Two.code n).row w) ↔ Bobbin.Two.halts w := by
  have l : (scan 0 w).ones.length≤2 := by rw [Bobbin.Two.countHigh];exact b
  rw [Bobbin.Two.place n w l,Bobbin.Two.raw]
  have p := (banks n (scan 0 w).write (idOf (scan 0 w).ones)).1
  rwa [Bobbin.Two.matched _ l] at p

private theorem resumed (n : Nat) {j r t e k : Nat}
    (p : t+r=11*j) (l : j≤114) (a : r+4≤e)
    (v : first (cut n t e) k) (u : r≤k) :
    Reports (edit n t e) (29+t+k) := by
  have h := gateAfter n p l a
  have q : first (run (cut n t e) r) (k-r) := by
    constructor
    · rw [←run_add,Nat.add_sub_of_le u]
      exact v.1
    intro i b
    rw [←run_add]
    exact v.2 _ (by omega)
  have g (i : Nat) (m : 29+t+r≤i) :
      edit n t e i=run (run (cut n t e) r) (i-(29+t+r)) := by
    rw [edit,if_neg (by omega),←run_add,show r+(i-(29+t+r))=i-(29+t) by omega]
  have s := record h q
  constructor
  · rw [g _ (by omega),show 29+t+k-(29+t+r)=k-r by omega]
    exact s.first
  · intro i m
    by_cases y : 29+t+r≤i
    · rw [g _ y];exact s.earlier _ (by omega)
    have z : word (edit n t e i) (-5) 7=word (run (board n 1 11) i) (-5) 7 := by
      apply Center.words_equal
      intro b f
      rw [edit]
      split
      · rfl
      rw [Bobbin.Two.Eleven.cut,Rounds.stable _ _ (by unfold site;omega),Bobbin.Two.upper,←run_add,
        show 29+(t+(i-(29+t)))=i by omega]
    rw [clear,z]
    exact before (socket n 1 11).rest.ready.armed (Bobbin.Two.Eleven.spatial n) (by omega)
  intro b
  obtain ⟨i,c,y,w⟩ := s.forever b
  exact ⟨29+t+r+i,by omega,by omega,by rw [g _ (by omega),Nat.add_sub_cancel_left];exact w⟩

/-- Ordinary eleven transmissions, the changed generated head at 129,
and the changed terminal read at 265. -/
theorem eleven (n : Nat) :
    Reports (run (board n 1 11)) (1349+26*n) ∧
    Reports (edit n 100 166) (1536+26*n) ∧ Reports (edit n 236 302) (1415+26*n) := by
  refine ⟨record (socket n 1 11).rest.ready.armed (Bobbin.Two.Eleven.spatial n),?_,?_⟩
  · rw [show 1536+26*n=29+100+(1407+26*n) by omega]
    exact resumed n (j:=10) (r:=10) rfl (by decide) (by decide)
      (Bobbin.Two.Eleven.generatedDelay n) (by omega)
  rw [show 1415+26*n=29+236+(1150+26*n) by omega]
  exact resumed n (j:=22) (r:=6) rfl (by decide) (by decide)
    (Bobbin.Two.Eleven.terminalDelay n) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
