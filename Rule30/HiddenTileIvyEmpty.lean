import Rule30.HiddenTileIvyAlarm

/-! The unique late inversion for state 00 gives a fixed
empty-queue word at one stationary site. It distinguishes
the empty tape from a pending zero followed by a one. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Feed Strike state)

def emptyWord (a : Nat) := wave 0 (65+a)
def emptyAt (r : Nat → Row) (s : Int) (t : Nat) := ∀a,a≤42250 → r (t+a) s=emptyWord a

variable {r : Nat → Row} {b : Nat → Slot} {t k : Nat}

theorem emptyAt.jumps (h : emptyAt r probe t) (a : Nat) (l : a≤42149) :
    jump r (t+a) ↔ a=0 ∨ a=99 := by
  rw [jump,Nat.add_assoc,h a (by omega),h _ (by omega),emptyWord,emptyWord,
    ←Nat.add_assoc,jumpAt]
  have x : Willow.older 0=false := by decide
  simp [pulseAt,x]
  omega

theorem emptyAt.quiet (h : emptyAt r probe t) (u : Nat) (l : t+99<u) (v : u≤t+99+42050) :
    ¬jump r u := by
  rw [show u=t+(u-t) by omega,h.jumps _ (by omega)]
  omega

theorem Signals.emptyLocate (g : Signals r b) (w : emptyAt r probe t) :
    ∃k u,t+99=anchor k+u ∧ 65<u ∧ u≤152899 := by
  have l : gate≤t+99 := by
    apply Classical.byContradiction
    intro e
    exact w.quiet _ (by unfold anchor;omega) (by unfold anchor gate period;omega) (g.tickFive 0)
  let k := (t+99-gate)/period
  let u := t+99-anchor k
  have q : t+99=anchor k+u ∧ u<194945 := by
    unfold u k anchor period
    unfold gate at *
    omega
  refine ⟨k,u,q.1,?_,?_⟩
  · obtain ⟨v,p,a,c⟩ := g.lateJump k
    have e : 18<u := Classical.byContradiction (fun e => w.quiet _ (by omega) (by omega) c)
    apply Classical.byContradiction
    intro h
    have j := g.tickFive k
    rw [show anchor k+5=t+(104-u) by omega,w.jumps _ (by omega)] at j
    omega
  have e : anchor (k+1)=anchor k+194945 := by unfold anchor period;omega
  exact Classical.byContradiction (fun a =>
    w.quiet _ (by omega) (by omega) (g.tickFive (k+1)))

theorem Signals.empty (g : Signals r b) (t : Nat) :
    emptyAt r probe t ↔ ∃k,t=anchor k+65 ∧ b k=0 := by
  constructor
  · intro w
    obtain ⟨k,u,p,l,a⟩ := g.emptyLocate w
    have c := (w.jumps 99 (by decide)).mpr (Or.inr rfl)
    rw [p,g.jumpAt _ _ a] at c
    unfold pulseAt at c
    rcases c with c|c|c|c|c|c|c|c
    all_goals first | exact ⟨k,by omega,c.2⟩ | omega
  rintro ⟨k,rfl,h⟩ a l
  rw [anchor,Nat.add_assoc,g k (65+a) (by unfold horizon;omega),h,emptyWord]

variable {x : Row} {f : Feed} {i : Slot} {d j : Nat}

theorem Ready.empty (g : Ready x f i) (t : Nat) :
    emptyAt (run x) 0 t ↔ ∃k,t=anchor k+65 ∧ state f 0 i k=0 := by
  have e := (Aligned.signals g).empty t
  simp only [emptyAt,trace] at e
  exact e

theorem Ready.editedEmpty (g : Ready x f i) (a : occupied x k) (v : Strike d j) (t : Nat) :
    emptyAt (veto x k d j) 0 t ↔ ∃u,t=anchor u+65 ∧ updated f 0 i k u=0 := by
  have e := (Aligned.revised g (k:=k) a v).empty t
  simp only [emptyAt,editedTrace] at e
  exact e

end Rule30.HiddenTile.Ivy
