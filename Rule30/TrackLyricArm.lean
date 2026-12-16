import Rule30.TrackLyricGuard

/-! The sender can afford enough startup slots to cover the whole
common header. The duration is one fixed finite constant, independent
of the encoded table and counters. No input-dependent tail is used. -/
namespace Rule30.TrackLyric.Guard
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East.StrikeGrid
open Sender (patch input East Frequent banner delivered)
open Release (mount Before requested)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program)
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1500

def duration (n : Nat) := (12+2*n)/524288
def stop := duration banner.length

def attach (n : Nat) := mount (receiver n)
abbrev install := attach stop

theorem attached (n : Nat) (aux : Word → Word) (u : Word) :
    East ((attach n aux).row u) u (aux u) := by
  rw [attach,Release.mountRow]
  exact Memory.east (repeats n) false (patch u (aux u))

theorem announces (n : Nat) (aux : Word → Word) (u : Word) :
    let x := (attach n aux).row u
    Release.Shows x (gate n x) := by
  dsimp only
  rw [attach,Release.mountRow]
  exact display n (patch u (aux u))

theorem reads (n : Nat) (aux : Word → Word) (u : Word) (i : Nat) (l : i≤n+1) :
    let x := (attach n aux).row u
    run x (524288*i+69537) 5=decide (i=n+1) ∧
    run x (524288*i+69556) (-8)=false ∧ ¬Penta.Toll.East.StrikeGrid.single x (524288*i+70515) := by
  dsimp only
  rw [attach,Release.mountRow]
  exact marker n (patch u (aux u)) i l

private theorem covers {i n : Nat} (h : 524288*i+69413<12+2*n) : i≤duration n := by
  unfold duration
  omega
private theorem lasts {n : Nat} (h : 36028798629576716≤12+2*n) : 68719479808≤duration n := by
  unfold duration
  omega
private theorem room {n m k age slot : Nat} (a : n≤m) (b : m+k+1≤age) (c : 13*age+5≤slot)
    (y d : Nat) : duration n+2≤slot+14*y+14*d := by
  unfold duration
  omega

theorem cover (i : Nat) (common : 524288*i+69413<12+2*banner.length) : i≤stop := covers common

theorem long : 68719479808≤stop := lasts Sender.horizon

theorem literal (aux : Word → Word) (u : Word) :
    East ((install aux).row u) u (aux u) :=
  attached stop aux u

theorem quiet (aux : Word → Word) (u : Word) (i : Nat)
    (common : 524288*i+69413<12+2*banner.length) :
    let x := (install aux).row u
    run x (524288*i+69537) 5=false ∧ run x (524288*i+69556) (-8)=false ∧
      ¬Penta.Toll.East.StrikeGrid.single x (524288*i+70515) := by
  have c := cover i common
  have h := reads stop aux u i (by omega)
  exact ⟨h.1.trans (decide_eq_false (by omega)),h.2⟩

theorem opens (aux : Word → Word) (u : Word) :
    run ((install aux).row u) (524288*(stop+1)+69537) 5=true :=
  (reads stop aux u (stop+1) (Nat.le_refl _)).1.trans (decide_eq_true rfl)

variable (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
  {keep : Nat → Bool} {delay : Nat → Nat}

private theorem sameStop : stop=duration banner.length := rfl

private theorem roomFor {u y : Word} {x : Row} {n hours : Nat} (z : hours=duration n)
    (q : TrackDuet.Ongoing program u) (l : n≤u.length)
    (e : East x u y) (d : Nat → Nat) (k : Nat) :
    hours+2≤delivered program x u.length y.length d k := by
  rw [z,delivered,Sender.offer,Sender.age e q]
  exact room l (Sender.lower program u k) (Sender.limits _).1 _ _

theorem ready (d : Nat → Nat) (k : Nat) :
    stop+2≤delivered program ((install aux).row (Sender.input p s))
      (Sender.input p s).length (aux (Sender.input p s)).length d k := by
  have q : TrackDuet.Ongoing program (Sender.input p s) :=
    (DoubleRelay.Bobbin.Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).ongoing
  exact roomFor sameStop q (Sender.compiled p s).length_le (literal aux _) d k

/-- Only the first grant after the marker has to be scheduled.
Earlier armed pickups are entirely unrestricted. -/
def Pending (keep : Nat → Bool) (delay : Nat → Nat) :=
  let x := (install aux).row (Sender.input p s)
  ∀j,stop+2≤j → Before (gate stop x) j →
    (Latch.granted x j ↔ requested program x (Sender.input p s).length
      (aux (Sender.input p s)).length keep delay j)

theorem cm2 (h : Pending p s aux keep delay) (f : Frequent keep) (t : Nat) :
    Sender.after ((install aux).row (Sender.input p s)) t ↔ Two.CM.Terminates p s := by
  let u := Sender.input p s
  refine Release.interpreter p s (literal aux u) (announces stop aux u)
    (delay:=delay) ?_ f t
  intro j a
  constructor
  · rintro ⟨l,b⟩
    exact (h j l a).mp b
  intro e
  have b : stop+2≤j := by
    obtain ⟨_,k,_,rfl⟩ := e
    exact ready p s aux delay k
  exact ⟨b,(h j b a).mpr e⟩

end Rule30.TrackLyric.Guard
