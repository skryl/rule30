import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoBank

/-! Execute all variable-length writes before the first receipt. Once a column sees its first 00, it receives the length symbol and gated payload twenty and twenty-two ticks later. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
variable {x y : Row} {s : Int} {n i t u : Nat}

def opening (i : Nat) := 6+60*i
def anchor (n i : Nat) := fromSite n i-3-30*↑i
def detector (n i : Nat) := anchor n i-30*↑n+1
def arrival (n i : Nat) := opening (n+i)

def view (x : Row) (_n i : Nat) := run x (opening i)
def incoming (x : Row) (n i : Nat) := command (view x n i) (anchor n i)
def outgoing (x : Row) (n i : Nat) := issue (view x n i) (anchor n i)
def delivered (x : Row) (n i : Nat) :=
  consume (run x (arrival n i)) (detector n i-1)

theorem early (e : i<n) : opening i+36<arrival n 0-1 := by
  unfold arrival opening;omega

theorem margin (e : i<n) :
    edge n i+↑(arrival n i+22)≤detector n i := by
  unfold edge pitch detector anchor arrival opening
  omega

theorem clipped (p : Data) (e : i<n) (l : t≤arrival n i+22)
    (a : detector n i≤s) : run (board p n) t s=run (localRow p n i) t s := by
  apply light_cone
  intro j b _
  exact same e (by have := margin e;omega)

theorem aligned (p : Data) (e : i<n) :
    Ready (view (localRow p n i) n i) (anchor n i) (p i).1 (p i).2 := by
  have g := move (launch (initial e p)) (5*i)
  rw [←run_add,show 6+12*(5*i)=opening i by unfold opening;omega,
      show fromSite n i-3-6*↑(5*i)=anchor n i by unfold anchor;omega] at g
  exact g

theorem passed (p : Data) (e : i<n) :
    Ready (run (localRow p n i) (arrival n i)) (detector n i-1) (p i).1 (p i).2 := by
  have a := move (aligned p e) (5*n)
  rw [view,←run_add,show opening i+12*(5*n)=arrival n i by unfold arrival opening;omega,
      show anchor n i-6*↑(5*n)=detector n i-1 by unfold detector;omega] at a
  exact a

theorem read (p : Data) (e : i<n) : incoming (board p n) n i=cmd p i := by
  have g := heads (aligned p e)
  unfold incoming command view
  rw [←run_add,←run_add,←run_add,
      clipped p e (by unfold arrival opening;omega) (by unfold detector;omega),
      clipped p e (by unfold arrival opening;omega) (by unfold detector;omega),
      clipped p e (by unfold arrival opening;omega) (by unfold detector;omega)]
  rw [command,view,←run_add,←run_add,←run_add] at g
  exact g

theorem writtenAt (p : Data) (e : i<n) :
    run (board p n) (opening i+24) (anchor n i-3)=(p i).1 ∧
    run (board p n) (opening i+36) (anchor n i-5)=((p i).1 && (p i).2) := by
  have a := sent (aligned p e)
  rw [view,←run_add,←run_add] at a
  rw [clipped p e (by unfold arrival opening;omega) (by unfold detector;omega),
      clipped p e (by unfold arrival opening;omega) (by unfold detector;omega)]
  exact a

theorem write (p : Data) (e : i<n) : outgoing (board p n) n i=msg p i := by
  rw [outgoing,issue,view,←run_add,←run_add,(writtenAt p e).1,(writtenAt p e).2,msg]
  cases (p i).1 <;> rfl

theorem FirstLow.copy (h : FirstLow x s t) (k : ∀j≤t,run y j s=run x j s) :
    FirstLow y s t := by
  refine ⟨h.positive,?_,?_,?_⟩
  · rw [k _ (by omega)];exact h.previous
  · rw [k _ (by omega)];exact h.now
  intro j e
  rw [k _ (by omega),k _ (by omega)]
  exact h.earlier _ e

theorem starts (p : Data) (e : i<n) :
    FirstLow (board p n) (detector n i) (arrival n i) := by
  have h := (initial e p).front
  rw [show fromSite n i=detector n i-1+3*↑(1+10*(n+i))
      by unfold detector anchor;omega] at h
  have w := bell h (by omega)
  rw [Int.sub_add_cancel,show 6*(1+10*(n+i))=arrival n i by unfold arrival opening;omega] at w
  exact w.copy fun j l => clipped p e (by omega) (by omega)

theorem signals (p : Data) (e : i<n) :
    run (board p n) (arrival n i+20) (detector n i)=(p i).1 ∧
    run (board p n) (arrival n i+22) (detector n i)=((p i).1 && (p i).2) := by
  have h := voltage (passed p e)
  rw [Int.sub_add_cancel,←run_add,←run_add] at h
  rw [clipped p e (by omega) (by omega),clipped p e (by omega) (by omega)]
  exact h

theorem receive (p : Data) (e : i<n) : delivered (board p n) n i=msg p i := by
  rw [delivered,consume,Int.sub_add_cancel,←run_add,←run_add,(signals p e).1,(signals p e).2,msg]
  cases (p i).1 <;> rfl

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
