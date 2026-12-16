import Rule30.MovingReelShortWindow

/-! All candidate starts around every regular return. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

variable {x : Row} {i : Retry} {t u k : Nat}

theorem during (h : Operating x u i) (k r : Nat) (l : r<10589) :
    hit x (moment u k+r) ↔ phase i k=.ready ∧ r=482 := by
  let p := departure (Retry.table (phase i k).readout.tally)
  have z : p=0 ↔ phase i k=.ready := (departure.zero _).trans (Retry.active _)
  rw [←z,←unique]
  constructor
  · intro a j
    have g := a j
    change run x (moment u k+r+j.val) (-948)=_ at g
    rw [Nat.add_assoc,h.listen _ _ (by omega)] at g
    exact g
  intro a j
  change run x (moment u k+r+j.val) (-948)=_
  rw [Nat.add_assoc,h.listen _ _ (by omega)]
  exact a j

theorem across (h : Operating x u i) (a : moment u k+10589≤t) (b : t<moment u (k+1)) :
    ¬ hit x t := by
  let r := t-(moment u k+10589)
  have l : r<2778 := by unfold r;unfold moment speed at *;omega
  intro g
  apply empty _ _ g free.1 l
  intro j w
  have q := listen (h.each k) (r+j) (by omega)
  rw [←run_add,show u+speed*k+(11692+(r+j))=t+j by unfold r moment;unfold moment at a;omega] at q
  exact q.symm

def seen (u : Nat) (i : Retry) (t : Nat) := ∃k,t=moment u k+482 ∧ phase i k=.ready
def Prelude (x : Row) (u : Nat) := ∀t,t<u+1103 → ¬hit x t

theorem timing (h : Operating x u i) (p : Prelude x u) (t : Nat) : hit x t ↔ seen u i t := by
  constructor
  · intro a
    have l : u+1103≤t := Nat.le_of_not_gt (fun b => p t b a)
    let k := (t-(u+1103))/speed
    have z : moment u k≤t ∧ t<moment u (k+1) := by unfold k moment speed;omega
    by_cases g : moment u k+10589≤t
    · exact False.elim (across h g z.2 a)
    have q := during h k (t-moment u k) (by omega)
    rw [Nat.add_sub_of_le z.1] at q
    obtain ⟨w,r⟩ := q.mp a
    exact ⟨k,by omega,w⟩
  rintro ⟨k,rfl,e⟩
  exact (during h k 482 (by decide)).mpr ⟨e,rfl⟩

theorem bornEarly {s : Register} (h : Born x s) : Prelude x 41 := by
  intro t l a
  apply empty _ _ a free.2.1 (r:=t) (by omega)
  intro j b
  exact (here h _ (by omega)).symm

theorem take102 {m : Nat} {v : Bool} (h : Courier x m v) (l : 102≤m) :
    ∃b,Courier (run x (10*m-1020)) 102 b := by
  induction m generalizing x v with
  | zero => omega
  | succ m ih =>
    by_cases e : m+1=102
    · rw [e,show 10*102-1020=0 by decide,run]
      rw [e] at h;exact ⟨v,h⟩
    rw [show 10*(m+1)-1020=10+(10*m-1020) by omega,run_add]
    exact ih h.next (by omega)

theorem onWay {a m : Nat} {v : Bool} (h : Journey x a m v) (l : 102≤m) :
    Prelude x (lead a m+17) := by
  intro t b g
  by_cases e : t+1020<lead a m
  · apply fieldClear (tune a m+5*↑t)
    intro j
    have f := g j
    change run x (t+j.val) (-948)=_ at f
    rw [h.tone _ (by omega),show tune a m+5*↑(t+j.val:Nat)=tune a m+5*↑t+5*↑(0+j.val:Nat)
      by omega] at f
    exact f
  obtain ⟨c,z⟩ := take102 h.start l
  let r := t-(lead a m-1020)
  apply empty _ _ g free.2.2 (r:=r) (by unfold r;omega)
  intro j u
  have q := coming z (r+j) (by unfold r;omega)
  rw [←run_add,←run_add,show a+(10*m-1020+(r+j))=t+j by
    unfold r lead;unfold lead at *;omega] at q
  exact q.symm

end Short
end Retry
end Rule30.MovingReel
