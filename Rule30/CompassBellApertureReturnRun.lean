import Rule30.CompassBellApertureReturnLane

/-!
Any finite payload entering the staggered register after d
crossings admits an arbitrary number of full turns. All turns,
including the last, precede one common fixed release program.
-/
namespace Rule30.Watched.Control.Twelve.Stagger.Return

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse (Decision Routed)

def clock (d n : Nat) := 30*d+120*n
def duration (d n : Nat) := clock d n+88
def line (d n w : Nat) := start (4*n+d) (4*n+d) w probe

def Enters (d w : Nat) (u v : Bool) :=
  safe (10*d) (pack d w)=true ∧ Word (go (10*d) (pack d w)) true u v

variable {d w : Nat} {u v : Bool}

theorem Enters.begin (h : Enters d w u v) (n : Nat) :
    Gap (line d n w) (30*d) (run (line d n w) (30*d)) ∧
    Position (run (line d n w) (30*d)) (4*n) u v := by
  obtain ⟨p,q⟩ := through h.1 (4*n)
  have e : pack (4*n+d) w=pack (4*n) (pack d w) := combine _ _ _
  rw [←e] at p q
  have g := paired (k:=4*n) (n:=d) p q (4*n) probe
  rw [Nat.add_comm d (4*n)] at g
  rw [line,g.eq]
  exact ⟨g,_,h.2,rfl⟩

theorem Enters.visit (h : Enters d w u v) (j k : Nat) :
    let s := line d (j+k) w
    Gap s (clock d j) (run s (clock d j)) ∧
    Position (run s (clock d j)) (4*k) u v := by
  obtain ⟨g,p⟩ := h.begin (j+k)
  rw [Nat.mul_add,Nat.add_comm (4*j) (4*k)] at p
  obtain ⟨t,q⟩ := p.turn j
  dsimp only [clock]
  rw [run_add]
  exact ⟨g.trans t,q⟩

theorem Enters.routed (h : Enters d w u v) (n : Nat) :
    Routed (line d n w) (duration d n) v := by
  obtain ⟨g,p⟩ := h.begin n
  obtain ⟨y,r,t⟩ := p.route
  rw [duration,clock,Nat.add_assoc]
  exact ⟨y,r,g.trans t⟩

theorem Enters.result (h : Enters d w u v) (n : Nat) :
    Decision (line d n w) (duration d n) v := (h.routed n).decision

theorem Enters.eventual (h : Enters d w u v) (n : Nat) :
    alarm.eventually (line d n w) ↔ v=true := by
  have e := (h.result n).2
  cases v
  · exact iff_of_false e (by decide)
  exact iff_of_true ⟨_,e.1⟩ rfl

/-- Observe all four additions in one turn of the unmodified run. -/
theorem Enters.stages (h : Enters d w u v) (j k : Nat) :
    let s := line d (j+(k+1)) w
    let y := run s (clock d j)
    Position y (4*k+4) u v ∧
    Position (run y 30) (4*k+3) (!u) (v ^^ u) ∧
    Position (run y 60) (4*k+2) u (!v) ∧
    Position (run y 90) (4*k+1) (!u) (!(v ^^ u)) ∧
    Position (run y 120) (4*k) u v := by
  have p := (h.visit j (k+1)).2
  rw [Nat.mul_succ] at p
  have b := p.next
  have c := b.next
  have e := c.next
  have f := e.next
  dsimp only
  rw [←run_add] at c e f
  rw [←run_add] at e f
  rw [←run_add] at f
  cases u <;> cases v <;> exact ⟨p,b,c,e,f⟩

/-- Change a single operand copy on a separate trajectory. At
the edit the two standard digit sites have not changed. On return
only the high digit has changed. Both verdicts include all ticks. -/
theorem Enters.live (h : Enters d w u v) (j k : Nat) :
    let s := line d (j+(k+1)) w
    let y := run s (clock d j)
    let z := altered y (4*(k+1)) u v
    y (site (4*(k+1)) 17)=(!u) ∧ y (site (4*(k+1)) 21)=u ∧
    z (site (4*(k+1)) 22)=u ∧ z (site (4*(k+1)) 35)=v ∧
    Position (run y 120) (4*k) u v ∧ Position (run z 120) (4*k) u (!v) ∧
    Decision s (duration d (j+(k+1))) v ∧
    Decision z (120*(k+1)+88) (!v) := by
  have p := (h.visit j (k+1)).2
  have q := p
  rw [Nat.mul_succ] at q
  exact ⟨p.bits.1,p.bits.2.1,p.same.1,p.same.2.1,(h.stages j k).2.2.2.2,
    q.reverse.2,h.result _,p.changed⟩

theorem Enters.opposite (h : Enters d w u v) (j k : Nat) :
    let s := line d (j+(k+1)) w
    let z := altered (run s (clock d j)) (4*(k+1)) u v
    alarm.eventually z ↔ ¬alarm.eventually s := by
  have e := ((h.visit j (k+1)).2.changed).2
  dsimp only
  rw [h.eventual]
  cases v
  · exact iff_of_true ⟨_,e.1⟩ (by decide)
  exact iff_of_false e (by decide)

def code (d n : Nat) (w : Code Nat) : Encoding :=
  let r := 4*n+d-8
  Control.encoding (fun _ => instructions r probe)
    (fun b => pack (r+8) (w b))

theorem installed (d n : Nat) (w : Code Nat) (b : List Bool) (e : 8≤4*n+d) :
    (code d n w).row b=line d n (w b) := by
  calc
    _=start (4*n+d-8+8) (4*n+d-8+8) (w b) probe :=
      fixed_program (fun _ => 4*n+d-8) (fun _ => 4*n+d-8) w (fun _ => []) b
    _=_ := by rw [Nat.sub_add_cancel e];rfl

end Rule30.Watched.Control.Twelve.Stagger.Return
