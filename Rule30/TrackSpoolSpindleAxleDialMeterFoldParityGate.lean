import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityRun

/-!
A two-tick consumer of the generated packet. The parity and the
strobe are literal bits. Both are causally necessary for the
conjunction. Each can be changed independently at the sampled row.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity
open Packet (Has trit evolve)
open Ruler (frame)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6700

def site (j : Int) (data : Bool) := if data then j-163 else j-160
def alter (x : Row) (j : Int) (data : Bool) : Row :=
  fun i=>if i=site j data then !x i else x i
def changed (p a d : Bool) := marker p a ^^^ (if d then 4096 else 32768)
def other (p a d : Bool) := if d then (!p && a) else (p && !a)
def Gate (x : Row) (j : Int) (p a : Bool) :=
  x (j-167)=p ∧ x (j-163)=(!p) ∧ x (j-160)=a ∧
  frame x 2 (j-164)=(p && a) ∧
  ∀d,alter x j d (site j d)=(!x (site j d)) ∧ (∀i,i≠site j d → alter x j d i=x i) ∧
    frame (alter x j d) 2 (j-164)=other p a d

theorem table : ∀p a : Bool,
    (marker p a).testBit 8=p ∧ (marker p a).testBit 12=(!p) ∧
    (marker p a).testBit 15=a ∧ (evolve (marker p a) 2).testBit 11=(p && a) ∧
    ∀d : Bool,(evolve (changed p a d) 2).testBit 11=other p a d ∧
      ∀i : Fin 16,(changed p a d).testBit i.val=
        if i.val=(if d then 12 else 15) then !(marker p a).testBit i.val
        else (marker p a).testBit i.val := by decide +kernel

variable {x : Row} {j : Int} {p a v : Bool} {n k : Nat}

theorem command.consume (h : command x j p a) : Gate x j p a := by
  obtain ⟨b,c,d,z,q⟩ := table p a
  rw [h 8 (by decide),show j-175+↑(8:Nat)=j-167 by omega] at b
  rw [h 12 (by decide),show j-175+↑(12:Nat)=j-163 by omega] at c
  rw [h 15 (by decide),show j-175+↑(15:Nat)=j-160 by omega] at d
  rw [Dial.advance (b:=12) h 2 (by decide) 11 (by decide),
    show j-175+↑(11:Nat)=j-164 by omega] at z
  refine ⟨b,c,d,z,?_⟩
  intro e
  refine ⟨if_pos rfl,fun _ l=>if_neg l,?_⟩
  have g : Has (alter x j e) (j-175) 16 (changed p a e) := by
    intro i l
    rw [(q e).2 ⟨i,l⟩,alter]
    change (if i=(if e then 12 else 15) then _ else _) = _
    simp only [h _ l]
    unfold site
    cases e <;> simp only [Bool.false_eq_true,if_true,if_false] <;> split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]
  have r := (q e).1
  rwa [Dial.advance (b:=12) g 2 (by decide) 11 (by decide),
    show j-175+↑(11:Nat)=j-164 by omega] at r

theorem Okay.gate (h : Okay x j (64*n) v) (l : k≤n) :
    Gate (frame x (fireAt k)) j (parity k) (hit k n v) ∧
    Gate (frame (flip (frame x (readAt k)) j) 16) j (parity k) (!(hit k n v)) := by
  obtain ⟨a,b⟩ := h.send l
  exact ⟨a.consume,b.consume⟩

theorem Okay.last (h : Okay x j (64*n) false) :
    (∀k,k<n → frame x (fireAt k+2) (j-164)=false) ∧
    frame x (fireAt n+2) (j-164)=parity n := by
  constructor
  · intro k l
    rw [Ruler.add,(h.gate (Nat.le_of_lt l)).1.2.2.2.1]
    simp [hit,live,endMark,Nat.ne_of_lt l]
  rw [Ruler.add,(h.gate (Nat.le_refl _)).1.2.2.2.1]
  simp [hit,live,endMark]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity
