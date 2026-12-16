import Rule30.QueueVetoCargoStop

/-! One fixed receiver. Both exteriors, the terminal contact
site and time and the position of the detector are common
to all data and both outcomes at a given width. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Repetition

def due (n : Nat) := date n+(72+129*(date n+1))
def terminalSite (n : Nat) : Int := 41*↑(date n+1)+31

variable (w : Word) (b : Bool)

def start := Copper.place (bare w b) (site w.length)
def contact := run (start w b) (date w.length)

theorem physicalSite (n : Nat) :
    site n+terminalSite n=station n+31 := by unfold site terminalSite;omega

theorem value : contact w b (terminalSite w.length)=b := by
  rw [contact,start,Copper.translate,physicalSite]
  exact (signal w b).2

theorem outside (i : Int) (l : i≠terminalSite w.length) :
    contact w false i=contact w true i := by
  have p := physicalSite w.length
  have g : station w.length=pin w.length-31+↑(date w.length) := rfl
  let x := site w.length+i-↑(date w.length)
  have q (z : Bool) : contact w z i=frame (bare w z) (date w.length) x := by
    rw [contact,start,Copper.translate,frame]
    unfold x
    rw [Int.sub_add_cancel]
  rw [q,q]
  have h : x≠pin w.length := by unfold x;omega
  rcases Int.lt_or_gt_of_ne h with u|u
  · rw [bare,bare,Copper.plug,Copper.plug,Copper.lower _ _ _ _ _ u,Copper.lower _ _ _ _ _ u]
  rw [carried _ _ _ u,carried _ _ _ u,apart,(ref.front _ _).2 _ u]

def toggle (n : Nat) (x : Row) : Row := fun i =>
  if i=terminalSite n then !(x i) else x i

theorem exchange : toggle w.length (contact w b)=contact w (!b) := by
  funext i
  rw [toggle]
  split
  · subst i
    rw [value,value]
  rename_i h
  cases b
  · exact outside _ _ h
  exact (outside _ _ h).symm

theorem hitAt (t : Nat) :
    Watched.alarm.fires (run (start w b) t) ↔ hit (run (bare w b) t) (site w.length) := by
  rw [atZero]
  simp only [start,hit,Copper.translate,Int.add_zero,Int.zero_add]

theorem rings : Watched.Control.First (start w false) (due w.length) := by
  obtain ⟨a,c⟩ := signal w false
  have q := (Copper.announce a (Copper.clean a.1 (Nat.lt_succ_self _)) c).1
  exact ⟨(hitAt ..).mpr q.1,fun i h e => q.2 i h ((hitAt ..).mp e)⟩

theorem quiet (t : Nat) : ¬Watched.alarm.fires (run (start w true) t) := by
  rw [hitAt]
  obtain ⟨a,c⟩ := signal w true
  have q := Copper.clean a.1 (Nat.lt_succ_self _)
  by_cases h : t<date w.length
  · obtain ⟨_,_,_,f⟩ := q
    exact f t h
  rw [show t=date w.length+(t-date w.length) by omega,run_add]
  exact (a.block c).1 _ _

theorem vetoed (u : Nat) :
    ¬Watched.alarm.fires (run (toggle w.length (contact w false)) u) := by
  rw [exchange,contact,←run_add]
  exact quiet _ _

theorem heartbeat : Failed (run (start w b)) 0 ↔ b=false := by
  obtain ⟨a,c⟩ := signal w b
  rw [start,Copper.centered,site,Copper.inTime a (Copper.clean a.1 (Nat.lt_succ_self _)),c]

end Rule30.QueueVeto.Cargo
