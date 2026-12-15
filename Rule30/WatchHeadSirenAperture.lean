import Rule30.WatchHeadSirenPort
import Rule30.WatchRanks

/-! A permanent listening station on the 155-cell wall. At the
second low pulse in each round three guard cells can accept a raw
low at site two. A high restores the low pulse and suppresses both
possible reports in this round, independently of the remaining data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Watched (alarm)
open Watched.Control (Gap act jump gate First)
abbrev receiver (v : Nat) := Watched.Control.launch [3] v
abbrev waiting (v : Nat) := Watched.Control.launch [] v

def armed (x : Row) := x 3=false ∧ x 4=true

/-- Test the input bit v[1] at site 2. All other bits are free beyond
the two guard cells. -/
def header (v : Nat) :=
  v.testBit 0=false ∧ v.testBit 2=false ∧ v.testBit 3=true

def next (v : Nat) := act 5 (act 3 v)

theorem lamp {v : Nat} (h : header v) :
    (receiver v) 1=false ∧ armed (receiver v) ∧ (receiver v) 2=v.testBit 1 :=
  ⟨h.1,h.2,rfl⟩

theorem readyAt {v : Nat} (a : (receiver v) 1=false) (h : armed (receiver v)) :
    header v := ⟨a,h⟩

theorem headValue (v : Nat) (h : header v) :
    (act 3 v).testBit 0=(!v.testBit 1) := by
  have a : ∀ i : Fin 32, header i.val → (act 3 i.val).testBit 0=(!i.val.testBit 1) := by
    unfold header;decide +kernel
  have b := Watched.initial v 5
  rw [Watched.Control.act_match (n:=1) 3 b 0 (by decide),b 1 (by decide)]
  apply a ⟨v%32,by omega⟩
  simp only [header,←b 0 (by decide),←b 2 (by decide),←b 3 (by decide)]
  exact h

theorem rearm {v : Nat} (h : header v) (a : v.testBit 1=true) :
    act 3 v%16=4 := by
  have z : ∀ i : Fin 256, header i.val → i.val.testBit 1=true → act 3 i.val%16=4 := by
    unfold header;decide +kernel
  have b := Watched.initial v 8
  rw [(Watched.Control.act_match (n:=4) 3 b).clip]
  apply z ⟨v%256,by omega⟩
  · simp only [header,←b 0 (by decide),←b 2 (by decide),←b 3 (by decide)]
    exact h
  exact (b 1 (by decide)).symm.trans a

theorem shield (v : Nat) (h : v%16=4) :
    (act 5 v).testBit 0=false ∧ (act 5 v).testBit 1=true := by
  have z : ∀ i : Fin 256, i.val%16=4 →
      (act 5 i.val).testBit 0=false ∧ (act 5 i.val).testBit 1=true := by decide +kernel
  have b := Watched.Control.act_match (n:=2) 5 (Watched.initial v 8)
  rw [b 0 (by decide),b 1 (by decide)]
  exact z ⟨v%256,by omega⟩ (by dsimp;omega)

theorem hit {v : Nat} (h : header v) (a : v.testBit 1=false) :
    First (receiver v) 4 := by
  have z : (act 3 v).testBit 0=true := by rw [headValue _ h,a];rfl
  exact (jump [3] v h.1).report ((gate ..).mpr z)

theorem miss {v : Nat} (h : header v) (a : v.testBit 1=true) :
    Gap (receiver v) 10 (receiver (next v)) ∧
      (next v).testBit 0=false ∧ (next v).testBit 1=true := by
  have z : (act 3 v).testBit 0=false := by rw [headValue _ h,a];rfl
  exact ⟨(jump [3] v h.1).trans (jump [] _ z),shield _ (rearm h a)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
