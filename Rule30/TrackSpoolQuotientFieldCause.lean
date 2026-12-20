import Rule30.TrackSpoolQuotientFieldLink

/-!
Every generated first marker used to complete a pair can control the
entire unbounded train. This theorem starts with the actual field board.
The test changes only that survivor, with no extra commands or restarts.
-/
namespace Rule30.TrackSpool.Quotient.Field.Divide
open LampStop.Octave (Op Edge Lane Part execute flow pass tape)
open Grid.Revisit.PhaseCounter hiding idle
open Grid.Revisit.PhaseCounter.Wheel.Hold (Held)
open Link (Cell)

def cut (n i : Nat) : Int := -(1224*↑(8*n+120+244*i+120:Nat))
def pivot (w : Tape) (i : Nat) := run (program w) (Link.begin w.length i)
def edited (w : Tape) (i : Nat) := Tap.changed (pivot w i) (cut w.length i)
def trial (w : Tape) (i t : Nat) :=
  if t<Link.tickAt w.length i then run (program w) t
  else run (edited w i) (t-Link.tickAt w.length i)

theorem only (w : Tape) (i : Nat) (r : Int) :
    trial w i (Link.tickAt w.length i) r≠run (program w) (Link.tickAt w.length i) r ↔
      r=cut w.length i-4 := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,edited,Tap.changed,pivot,
    ←run_add,Wheel.Edit.flip,HiddenTile.Cascade.set,Link.tickAt]
  by_cases g : r=cut w.length i-4 <;> simp [g]

def Live (w : Tape) (u v : List Cell) :=
  Link.strip w=u++Link.hit::v ∧ (mask false (program w) w.length)[u.length]?=some true

variable {w : Tape} {u v : List Cell}

theorem live : Live w u v ↔ Link.Present w u v := by
  rw [Live,Link.Present,display,Link.physical]

theorem eligible (w : Tape) :
    (∃u v,Live w u v) ↔ 0<w.count true ∧ w.count true%4=0 := by
  simp only [live,Link.eligible]

theorem participant (w : Tape) (i : Nat) (r : w.count true%4=0)
    (h : (mask true (program w) w.length)[i]?=some true) :
    ∃y z,Live w y z ∧ y.length=i := by
  simp only [live]
  apply Link.participant w i r
  rw [Link.physical,←display]
  exact h

theorem Live.ready (h : Live w u v) :
    let n := Link.slots w.length
    let j := cut w.length u.length
    let x := pivot w u.length
    Edge x j .a 0 ∧ ∀r,r<j → x r=tape j (.s34::Link.rest v) (feed n) r := by
  obtain ⟨a,b⟩ := through 0 (Link.front w u) (.s34::Link.rest v)
  have g := Link.split w u v h.1
  rw [←g,Link.front_step w u (live.mp h).active.1,Link.front_size] at a
  rw [←g,Link.size,Link.front_size] at b
  exact ⟨a,b⟩

theorem Live.normal (h : Live w u v) :
    let t := Link.tickAt w.length u.length
    let j := cut w.length u.length-4
    run (program w) t j=true ∧ run (program w) (t+7104) (j-2448)=true ∧
    trial w u.length (t+7104) (j-2448)=false := by
  obtain ⟨a,b⟩ := h.ready
  have p := Link.dual (v:=v) a b
  have k := (Link.swapped (v:=v) a b).1
  rw [pivot,←run_add,←run_add] at p
  dsimp only
  rw [show cut w.length u.length-4-2448=cut w.length u.length-2452 by omega,
    trial,if_neg (by omega),Nat.add_sub_cancel_left]
  exact ⟨p.1,p.2,k⟩

theorem Live.layout (h : Live w u v) :
    Link.slots w.length=8*w.length+120+244*u.length+120+((Link.rest v).length+1) := by
  have e := congrArg List.length (Link.split w u v h.1)
  rw [Link.size,List.length_append,Link.front_size,List.length_cons] at e
  exact e

theorem Live.prompt (h : Live w u v) :
    Link.tickAt w.length u.length≤age (Link.slots w.length) := by
  rw [h.layout,Link.tickAt,Link.begin,age]
  omega

theorem Live.launch (h : Live w u v) :
    let n := Link.slots w.length
    Held (run (edited w u.length) (age n-Link.tickAt w.length u.length)) (exit n) (mark true) := by
  obtain ⟨a,b⟩ := h.ready
  simp only [tape] at b
  obtain ⟨g,t⟩ := Tap.exchange (u:=true) a b
  obtain ⟨d,e⟩ := flow g t
  have y : cut w.length u.length-1224-1224*↑(Link.rest v).length=
      -(1224*↑(Link.slots w.length)) := by rw [h.layout,cut];omega
  rw [y,show Tap.target true=1 by rfl,Link.rest_step _ (live.mp h).active.2.2] at d
  rw [y] at e
  obtain ⟨k,l⟩ := pass (a:=.probe) d e
  have z : Part.probe.port (-(1224*↑(Link.slots w.length)))=exit (Link.slots w.length) := by
    unfold Part.port exit;rw [show Part.probe.cost=897 by rfl];omega
  rw [z,←run_add,←run_add] at k l
  have r : age (Link.slots w.length)-Link.tickAt w.length u.length=
      3489+3552*(Link.rest v).length+Part.probe.cost := by
    rw [h.layout,age,Link.tickAt,Link.begin,show Part.probe.cost=897 by rfl]
    omega
  dsimp only
  rw [r,Nat.add_assoc,edited]
  exact ⟨k,l⟩

end Rule30.TrackSpool.Quotient.Field.Divide
