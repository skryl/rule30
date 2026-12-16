import Rule30.ForwardLoomBraidBell110LinkShield

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def restored (x : Row) := view (run x 7177) 6
def Branch (x : Row) := Retained x ∧ read (restored x)=false
def Suppress (x : Row) := Branch x ∧ read (face (run x 7201))=false
def history (x : Row) (t : Nat) := if t<2878 then run (seed true) t else run x (t-2878)

variable {x : Row} {i : Int} {t : Nat}

theorem Retained.sensor (h : Retained x) (l : t≤7177) :
    run x t (-878)=run before t (-878) := by
  let j := -1933-(↑t:Int)
  have e : -878=1055+j+↑t := by unfold j;omega
  rw [e]
  by_cases b : j≤ -8227
  · exact h.below l b
  rw [←upperPatch _ _ _ (by omega),←upperPatch before _ _ (by omega)]
  exact h.border l (.inr (by unfold j;omega))

theorem Retained.contact (h : Retained x) (a : i<8) :
    run x 7177 i=run before 7177 i := by
  let j := i-8232
  have e : i=1055+j+↑(7177:Nat) := by unfold j;omega
  rw [e]
  by_cases b : j≤ -8227
  · exact h.below (by decide) b
  rw [←upperPatch _ _ _ (by omega),←upperPatch before _ _ (by omega)]
  exact h.tip (by unfold j;omega)

theorem Retained.ready (h : Retained x) (l : i<2) :
    restored x i=face (seed true) i := by
  have a := h.contact (i:=6+i) (by omega)
  rw [before,←run_add] at a
  exact a

theorem Retained.agrees (h : Retained x) (l : t<7213) :
    run x t (-878)=run before t (-878) := by
  by_cases b : t≤7177
  · exact h.sensor b
  rw [show t=7177+(t-7177) by omega,run_add,run_add]
  apply light_cone
  intro j _ r
  exact h.contact (by omega)

theorem Retained.safeStart (h : Retained x) (l : t<7201) : ¬mark x t := by
  intro g
  apply (begins true).quiet (t:=2878+t) (by unfold period;omega)
  rw [East.split]
  intro i
  have a := h.agrees (t:=t+i.val) (by omega)
  exact a.symm.trans (g i)

theorem Retained.front (h : Retained x) :
    LeftEq (restored x) (tail hold) ∧ header (restored x) := by
  have b := (begins true).opening.front
  constructor
  · intro i l
    rw [h.ready (by omega)]
    exact b.1 i l
  intro j l
  rw [h.ready (by omega)]
  exact b.2 j l

theorem Retained.prior (h : Retained x) : Has (restored x) (-30) 30 Link.prior := by
  intro j l
  rw [h.ready (by omega)]
  exact (begins true).control30 j l

theorem Branch.again (h : Branch x) : Station (run x 7201) true := by
  have q := select (y:=hold) h.1.front.1 h.1.front.2
  dsimp only at q
  have u : view (run (restored x) 7) (-6)=run x 7184 := by
    funext i
    rw [restored,view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [u,h.2] at q
  have r := consume (y:=hold) q.1 q.2
  rw [←run_add] at r
  exact ⟨r.1,r.2.1,fun _ => r.2.2,fun a => nomatch a⟩

theorem Suppress.absent (h : Suppress x) (t : Nat) : ¬mark x t := by
  by_cases l : t<7201
  · exact h.1.1.safeStart l
  have s := h.1.again
  by_cases b : t<17280
  · have q := s.quiet (t:=t-7201) (by unfold period;omega)
    rwa [←East.split,Nat.add_sub_of_le (by omega)] at q
  have q := s.release
  rw [h.2,←run_add] at q
  have z := q.vertical (t-17280)
  rw [←East.split,show 7201+period+(t-17280)=t by unfold period;omega] at z
  simp [z]

theorem Suppress.noAlarm (h : Suppress x) (t : Nat) :
    ¬Cert.detector.fires (history x t) := by
  rw [history]
  split
  · rename_i g
    exact fun a => (begins true).quiet (t:=t) (by unfold period;omega) (Cert.implies a)
  exact fun a => h.absent _ (Cert.implies a)

theorem Suppress.noMark (h : Suppress x) (t : Nat) :
    ¬Matches (fun u => history x u sensor) t := by
  intro g
  by_cases l : t<2878
  · apply (begins true).quiet (t:=t) (by unfold period;omega)
    intro j
    have a := g j
    change history x (t+j.val) sensor=_ at a
    rw [history] at a
    split at a
    · exact a
    have z := h.1.1.sensor (t:=t+j.val-2878) (by omega)
    rw [before,←run_add,Nat.add_sub_of_le (by omega)] at z
    exact z.symm.trans a
  apply h.absent (t-2878)
  intro j
  have a := g j
  change history x (t+j.val) sensor=_ at a
  rw [history,if_neg (by omega),show t+j.val-2878=t-2878+j.val by omega] at a
  exact a

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
