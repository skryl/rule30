import Rule30.WatchHeadCanalSoloWaitRecords

/-! Lowering the generated high leaves the same listening state
in service for four further returns and keeps the alarm quiet forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def lower (x : Row) (j : Int) : Row := fun i => if i=j+92 then false else x i
def changed (x : Row) (j : Int) (t : Nat) :=
  if t<176 then run x t else run (lower (run x 176) (j+16)) (t-176)

variable {x : Row} {j : Int}

theorem keeps (h : Waiting x j) (b : Signal x j) :
    Waiting (run (lower x j) 22) (j+2) := by
  have e : Waiting (lower x j) j := by
    refine ⟨?_,?_⟩
    · intro i l;rw [lower,if_neg (by omega),h.west i l]
    intro i l;rw [lower,if_neg (by omega),h.packet i l]
  apply e.next
  apply blank
  intro i l
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · rw [lower,if_pos (by omega)];decide
  rw [lower,if_neg (by omega),←b 1 (by decide)]
  decide +kernel

theorem vetoed (h : Prefix x j 512 start) :
    Prefix (lower (run x 176) (j+16)) (j+16) 320 veto := by
  have a := arrived h
  refine ⟨?_,?_⟩
  · intro i l;rw [lower,if_neg (by omega),a.west i l]
  intro i l
  have z : ∀u : Fin 320,veto.testBit u.val=
      if u.val=92 then false else (roll start 16).testBit u.val := by decide +kernel
  have f : veto.testBit i=if i=92 then false else (roll start 16).testBit i := z ⟨i,l⟩
  rw [f,lower,a.packet i l]
  by_cases q : i=92
  · rw [if_pos q,if_pos (by omega)]
  rw [if_neg q,if_neg (by omega)]

theorem intervention (h : Prefix x j 512 start) (l : 137≤j) :
    Returns (lower (run x 176) (j+16)) (j+16) 4 ∧
    ∀t,changed x j t 0=beatAt j t 0 := by
  have a := vetoed h
  refine ⟨lapsOk a (by decide) extended,?_⟩
  intro t
  rw [changed]
  split
  · exact (lapsOk h (by decide) first).prior l (by omega)
  rw [closedQuiet a (by omega) (by decide) stopped.1 stopped.2]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

def install (j : Int) (w : Nat) (z : Row) : Row := fun i =>
  if i<j then Steer.wall j i else if i<j+512 then w.testBit (i-j).toNat else z i

theorem loaded (j : Int) (w : Nat) (z : Row) :
    Prefix (install j w z) j 512 w := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i l
  rw [install,if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]

theorem pair (j : Int) (z : Row) (l : 137≤j) :
    Alarm (install j start z) ∧ ¬Alarm (install j control z) ∧
    ∀i,install j start z i ≠ install j control z i ↔ i=j+133 := by
  refine ⟨(received (loaded ..) l).2.2.2,(quietControl (loaded ..) l).2.2.2,?_⟩
  intro i
  by_cases g : i<j
  · simp [install,g,show i≠j+133 by omega]
  by_cases f : i<j+512
  · have q := oneCell (loaded j start z) (loaded j control z) (i-j).toNat (by omega)
    rw [show j+↑(i-j).toNat=i by omega] at q
    rw [q];omega
  simp [install,g,f,show i≠j+133 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
