import Rule30.TrackSpoolSpindlePassFixed

/-!
A live control intervention in a finite lane. Whether this slot
survives the thinning is specified by its ordinal, independently
of the two possible literal records. An intervention on a retained
record determines every subsequent byte of that lane until it drops.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile (Strip)
open HiddenTile.Cascade (change)
open Ruler (frame)
set_option maxHeartbeats 4000000

variable {x : Row} {j : Int} {m : Mode} {ms : List Mode} {a : Bool} {i k n : Nat}

theorem Stock.write (s : Stock x j (m::ms)) (l : m≠.vacant) :
    Strip x (j-14) 14 Spindle.write := by
  have q : sender m=Spindle.write := by cases m <;> first | rfl | contradiction
  rw [←q]
  intro i r
  rw [show j-14+↑i=j-24+↑(10+i) by omega,s.first _ (by omega)]
  exact (table m).2.2.2.1 ⟨i,r⟩

theorem Stock.read (s : Stock x j (m::ms)) :
    Strip (frame x 7) (j-14-10) 10 (receiver m) := by
  rw [show j-14-10=j-24 by omega]
  exact (Quotient.Delay.Select.steps s.first 7).trim (by decide) (table m).2.2.2.2.1

theorem Stock.unaffected {t : Nat} {p : Int} (s : Stock (frame x t) j ms)
    (h : j+2*↑t≤p) (b : Bool) :
    Stock (frame (HiddenTile.Cascade.set x p b) t) j ms := by
  intro i l
  rw [distant _ _ (by omega),s _ l]

theorem edited (m : Mode) (h : m≠.vacant) (a b : Bool) :
    (Quotient.Delay.Select.advance
      (change (2^10*record a+receiver m) 18 b) 7)%256=ink (after m b) := by
  cases m
  · exact (changed a b).1
  · cases a <;> cases b <;> decide
  contradiction

theorem one (h : Lane x j i k (n+1) a) (l : 2^k∣i) (b : Bool) :
    let z := First x j b
    frame x 1 (j+4)=a ∧ z (j+4)=b ∧ (∀p,p≠j+4 → z p=frame x 1 p) ∧
    Y (frame z 6) (j-14) b ∧ Lane (frame z 13) (j-24) i (k+1) n b := by
  obtain ⟨g,s⟩ := h
  rw [schedule] at s
  have r := s.again g
  rw [show 14=1+13 by rfl,Ruler.add] at r
  rw [select,if_pos l] at g
  have d : mode i k≠.vacant := by rw [mode,if_pos l];split <;> decide
  obtain ⟨u,v⟩ := switchX (a:=a) g (s.write d) b
  have w : Strip (frame (First x j b) 6) (j-14-10) 10 (receiver (mode i k)) := by
    intro i l
    rw [First,distant _ _ (by omega),←Ruler.add]
    exact s.read i l
  have f : Record (frame (First x j b) 6) (j-14) (now (mode i k) b) := by
    rw [now,if_neg d];exact v
  have p := HiddenTile.Pace.join (l:=10) w f (table (mode i k)).2.2.1
  have t : Letter (frame (frame (First x j b) 6) 7) (j-14-↑(10:Nat)) (after (mode i k) b) :=
    (Quotient.Delay.Select.steps p 7).trim (by decide) ((table _).2.2.2.2.2 b).2.1
  rw [←Ruler.add,show j-14-↑(10:Nat)=j-24 by omega,afterSlot] at t
  exact ⟨u,by rw [First,HiddenTile.Cascade.set,if_pos rfl],
    fun p e => by rw [First,HiddenTile.Cascade.set,if_neg e],v,t,r.unaffected (by omega) b⟩

theorem two (h : Lane x j i k (n+1) a) (l : 2^k∣i) (b : Bool) :
    let z := Second x j b
    frame x 7 (j-6)=a ∧ z (j-6)=b ∧ (∀p,p≠j-6 → z p=frame x 7 p) ∧
    Lane (frame z 7) (j-24) i (k+1) n b := by
  have e := (Lane.step h).1
  obtain ⟨g,s⟩ := h
  rw [schedule] at s
  have r := s.again g
  rw [show 14=7+7 by rfl,Ruler.add] at r
  rw [select,if_pos l] at e
  have q : Y (frame x 7) (j-14) a := e
  have d : mode i k≠.vacant := by rw [mode,if_pos l];split <;> decide
  have p := HiddenTile.Pace.join (l:=10) s.read q (table (mode i k)).2.2.1
  have f := HiddenTile.Cascade.edit p 18 b
  rw [show j-14-↑(10:Nat)+↑(18:Nat)=j-6 by omega] at f
  have t : Letter (frame (Second x j b) 7) (j-14-↑(10:Nat)) (after (mode i k) b) :=
    (Quotient.Delay.Select.steps f 7).trim (by decide) (edited _ d a b)
  rw [show j-14-↑(10:Nat)=j-24 by omega,afterSlot] at t
  have y := q 8 (by decide)
  rw [show j-14+↑(8:Nat)=j-6 by omega] at y
  exact ⟨y.trans (by cases a <;> decide),by rw [Second,HiddenTile.Cascade.set,if_pos rfl],
    fun p e => by rw [Second,HiddenTile.Cascade.set,if_neg e],t,r.unaffected (by omega) b⟩

theorem later (h : Lane x j i k n a) (r : Nat) (l : r≤n) :
    Lane (frame x (14*r)) (axis j r) i (k+r) (n-r) a := by
  induction r with
  | zero => simpa [axis,Ruler.origin] using h
  | succ r ih =>
    have c := ih (by omega)
    rw [show n-r=n-(r+1)+1 by omega] at c
    rw [Nat.mul_succ,Ruler.add,show axis j (r+1)=axis j r-24 by unfold axis;omega]
    exact c.step.2

end Rule30.TrackSpool.Spindle.Pass
