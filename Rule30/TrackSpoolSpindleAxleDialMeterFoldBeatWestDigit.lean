import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestDefect

/-!
The defect excludes bounded periods. Each real doubling furnishes
a new physical digit on a distinct ray with a permanently low neighbor.
No replacement of a single cell is required.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
open ZeroReturn (parity Defect)
set_option maxRecDepth 5400
set_option maxHeartbeats 2800000

structure Digit (x : Row) (p : Nat) where
  site : Int
  tick : Nat
  prior : Clock.Returns x (site-1) tick p
  clear : ∀s,tick≤s → ray x s (site-1)=false
  flip : ∀s,tick≤s → ray x (s+p) site=(!ray x s site)

variable {x : Row} {t p : Nat} {b : Bool} {u : ZeroReturn.State}

theorem actual (h : u.Ready x) (q : parity u.output=true) : Nonempty (Digit x u.width) := by
  obtain ⟨_,top,_,f⟩ := ZeroReturn.event u.positive u.word h
  let d := (u.next x).site
  let s := (u.next x).tick
  refine ⟨⟨d,s,?_,h.next.1,?_⟩⟩
  · intro j l
    let k := (d-1-j).toNat
    have z := (top.left k).2
    have eq : u.site+↑(ZeroReturn.distance u.positive u.word)-↑k=j := by
      change (u.site+↑(ZeroReturn.distance u.positive u.word)+1)-1≥j at l
      dsimp [k,d,ZeroReturn.State.next,ZeroReturn.State.len]
      omega
    rw [eq] at z
    rw [z (s+u.width) (by change s≤_;omega),z s (Nat.le_refl _)]
    exact ZeroReturn.Word.period _ _
  intro j a
  have v := f j a
  change parity (ZeroReturn.scatter u.positive u.word)=true at q
  rw [q,Bool.xor_true] at v
  exact v

theorem nearest (h : u.Ready x) {j : Int} (e : Defect x j 28) (m : Nat) :
    ∃r,(u.rounds x r).width=(u.rounds x m).width ∧ parity (u.rounds x r).output=true := by
  have go (d i : Nat) (a : parity (u.rounds x (i+d)).output=true) :
      ∃r,(u.rounds x r).width=(u.rounds x i).width ∧ parity (u.rounds x r).output=true := by
    induction d generalizing i with
    | zero => exact ⟨i,rfl,a⟩
    | succ d ih =>
      by_cases z : parity (u.rounds x i).output=true
      · exact ⟨i,rfl,z⟩
      rw [show i+(d+1)=i+1+d by omega] at a
      obtain ⟨r,w,g⟩ := ih _ a
      rw [(h.forever i).2.2,if_neg z] at w
      exact ⟨r,w,g⟩
  obtain ⟨r,l,d,_⟩ := h.doubles e m
  exact go (r-m) m (by rwa [Nat.add_sub_of_le l])

def half (i : Nat) := 4*2^i

theorem Fan.rank (h : Fan x t false b) (i : Nat) :
    let c := originClock t b
    ∃k,(c.rounds x k).width=half i ∧ parity (c.rounds x k).output=true := by
  have v := h.main.clocked
  induction i with
  | zero => exact nearest v h.defect 0
  | succ i ih =>
    obtain ⟨k,w,r⟩ := ih
    obtain ⟨m,z,p⟩ := nearest v h.defect (k+1)
    rw [(v.forever k).2.2,if_pos r,w] at z
    exact ⟨m,by rwa [half,Nat.pow_succ,←Nat.mul_assoc],p⟩

theorem Fan.unbounded (h : Fan x t false b) (i : Nat) : Nonempty (Digit x (half i)) := by
  obtain ⟨k,w,r⟩ := h.rank i
  rw [←w]
  exact actual (h.main.clocked.forever k).1 r

noncomputable def Fan.digit (h : Fan x t false b) (i : Nat) : Digit x (half i) :=
  Classical.choice (h.unbounded i)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
