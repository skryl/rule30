import Rule30.MovingReelReload

/-! The five raw input letters supply a first triple and two
independent bits of recurrent state. No new data are supplied
after the switch to the generated loop. -/
namespace Rule30.MovingReel
open HiddenTile

def initial (a b c d e : Bool) : Register :=
  ⟨rule a b c,rule b c d,rule c d e⟩

def engine (b c d e : Bool) (p : Modes) :=
  Holly.loadAll (front b c d e) (entry (d ^^ e) p)

def loop (a b c d e : Bool) (p : Modes) := layout a b c (engine b c d e p)

theorem chosen (a b c d e : Bool) :
    branch (d ^^ e) (initial a b c d e)=true := by decide +revert

variable {x : Row} {p : Modes} {a b c d e : Bool}

theorem Linked.loop (h : Linked x (engine b c d e p) a b c) :
    Running (station x) p (initial a b c d e) := by
  have v : Holly.Packet (enter (run x 80))
      (Holly.loadAll (front b c d e ++ []) (entry (d ^^ e) p)) (inlet (rule a b c)) := by
    rw [List.append_nil,←h.first]
    exact h.packet
  have r := Holly.execute (fs:=front b c d e) (gs:=[]) v
  rw [front.orders,show (front b c d e).length=9 by rfl,Holly.loadAll] at r
  have t := receiveRegister (s:=initial a b c d e) r (chosen a b c d e)
  rw [←Recurrent.frame_add] at t
  rw [station.eq]
  exact t

theorem loop.running (a b c d e : Bool) (p : Modes) :
    Running (station (loop a b c d e p)) p (initial a b c d e) :=
  (linked a b c (engine b c d e p)).loop

def position (n : Nat) : Int := -47572-8*↑n
def date (n : Nat) := 103081+14*n

theorem physicalLap (x : Row) (k : Nat) (j : Int) :
    lap (station x) k j=run x (date k) (position k+j) := by
  unfold lap station
  rw [Recurrent.translate,←run_add,date,position]
  congr 1
  omega

theorem loop.visit (a b c d e : Bool) (p : Modes) (k : Nat) :
    let x := loop a b c d e p
    let s := (initial a b c d e).current p k
    run x (date k) (position k)=s.c ∧
    run x (date k) (position k+1)=(!s.b) ∧
    run x (date k) (position k+2)=(!s.a) ∧
    run x (date (k+1)) (position (k+1)+2)=rule s.a s.b s.c := by
  obtain ⟨r,g,h⟩ := Register.cells ((loop.running a b c d e p).each k).2
  rw [physicalLap,Int.add_zero] at r
  rw [physicalLap] at g h
  have v := (loop.running a b c d e p).report k
  unfold station at v
  rw [Recurrent.translate,←run_add,
    show 2-8*↑(k+1:Nat)-47572=position (k+1)+2 by unfold position;omega] at v
  exact ⟨r,g,h,v⟩

end Rule30.MovingReel
