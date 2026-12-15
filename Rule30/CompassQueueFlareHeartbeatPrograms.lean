import Rule30.CompassQueueFlareHeartbeat

/-! A period-eleven oscillator. A clock break is tested by one
local delay, with no knowledge of the launch index or phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat
open Pulse (Word)
open Bell.Crest.Scan.Relay (Form FirstMark)
open Flare.Relay (program target)

def pulse (t : Nat) := (0x7de:Nat).testBit (t%11)

theorem pattern (n t : Nat) : high n t=pulse (t+7*n) := by
  have b : ∀ i : Fin 11, bit (40+39*↑i.val)=(0x7de:Nat).testBit i.val := by
    decide +kernel
  rw [high,idle,pulse,same (j:=40+39*↑((t+7*n)%11)) (by unfold offset site;omega)]
  exact b ⟨_,by omega⟩

theorem least {n p : Nat} (a : 0<p) (b : ∀ t,high n (t+p)=high n t) : 11≤p := by
  have fixed : ∀ i : Fin 11, pulse i.val=pulse 0 →
      pulse (5+i.val)=pulse 5 → i.val=0 := by decide +kernel
  have q (j : Nat) : pulse (j+p)=pulse j := by
    have u := b (4*n+j)
    rw [pattern,pattern,pulse,pulse] at u
    rw [show (4*n+j+p+7*n)%11=(j+p)%11 by omega,
      show (4*n+j+7*n)%11=j%11 by omega] at u
    exact u
  by_cases y : p<11
  · have r : p=0 := fixed ⟨p,y⟩ (by simpa using q 0) (q 5)
    omega
  omega

variable {x : Row} {n d : Nat} {w : Word}

theorem rhythm (h : Armed x (site n)) (q : ¬rings x) :
    intact x ∧ (∀ t, run x t 2=pulse (t+7*n)) ∧
      ∀ p,0<p → (∀ t,run x (t+p) 2=run x t 2) → 11≤p := by
  refine ⟨(exact_clock h).mpr q,fun t => (forever h q _).trans (pattern _ _),?_⟩
  intro p a b
  exact least (n:=n) a (fun t => by rw [←forever h q,←forever h q,b])

theorem panel_clock (w : Word) :
    (∃ t,lost (Bell.Crest.Scan.Panel.code.row w) t) ↔
      Halts CTS.next target.marked (CTS.initial program w) :=
  (local_test (armed w)).trans (panel w)

theorem panel_break (w : Word) (t : Nat) :
    breaks (Bell.Crest.Scan.Panel.code.row w) t ↔
      ∃ k,FirstMark w (3*k+1) ∧ t=39+286*k := by
  cases t with
  | zero =>
    refine iff_of_false ?_ ?_
    · intro a;have := a.1.1;omega
    rintro ⟨_,_,g⟩;omega
  | succ t => rw [pair_time (armed w),date]

theorem cut_clock (f : Form w) :
    (∃ t,lost (Cut.Double.install.row w) t) ↔
      Halts CTS.next target.marked (CTS.initial program w) :=
  (local_test (Cut.Double.armed w)).trans (cut f)

theorem grove_clock (l : w.length=2^d) :
    (∃ t,lost (Grove.code.row (Grove.input d w)) t) ↔
      Halts CTS.next Grove.target.marked (Grove.home (Grove.input d w)) := by
  rw [←grove l,Grove.installed l]
  exact local_test (Cut.Double.armed _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat
