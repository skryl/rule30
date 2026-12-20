import Rule30.TrackSpoolSpindleAxleDialMeter

/-!
For a mixed tape, all sites strictly west of its endpoint remain
unchanged at every twelve-tick seam until the controller arrives.
The interior of the receiver will only need the last 24 such sites.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Packet (Has trit)
open Weighted (Q)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800

structure Holds (x : Row) (j : Int) (t : Nat) : Prop where
  aligned : 12 ∣ t
  keep : ∀m,12*m≤t → Below (frame x (12*m)) x j

variable {x : Row} {j i : Int} {t v s n a b : Nat} {q : Q} {p w : Program} {c : Part}

theorem Holds.part (h : Holds x j t) (l : i≤j) : Holds x i t :=
  ⟨h.aligned,fun _ m => (h.keep _ m).part l⟩

theorem Holds.then (h : Holds x j t) (f : Holds (frame x t) j v) : Holds x j (t+v) := by
  refine ⟨Nat.dvd_add h.aligned f.aligned,?_⟩
  intro m l
  by_cases a : 12*m≤t
  · exact h.keep m a
  obtain ⟨k,rfl⟩ := h.aligned
  rw [show 12*m=12*k+12*(m-k) by omega,Ruler.add]
  exact (f.keep _ (by omega)).trans (h.keep _ (Nat.le_refl _))

theorem during (h : Stable x j) (last : Has x (j-24) 24 s) (r : Has x (j-24) n a)
    (ok : Weighted.verify s b n a t=true) : Holds x j (12*t) := by
  induction t generalizing x n a with
  | zero =>
    refine ⟨by decide,?_⟩
    intro m l
    rw [show 12*m=0 by omega,Ruler.origin]
    exact fun _ _=>rfl
  | succ t ih =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have w := clip r 4 (by have := ok.1.1;omega)
    have u := w.replace ok.1.1 ok.1.2
    have e : Below (frame x 12) x j := by
      intro k l
      by_cases d : k<j-24
      · exact h.1 k d
      have q := (u (k-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rw [show j-24+↑(k-(j-24)).toNat=k by omega] at q
      exact q
    have l : Holds x j 12 := by
      refine ⟨by decide,?_⟩
      intro m b
      rcases (show m=0 ∨ m=1 by omega) with g|g
      · rw [g,Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
      rw [g];exact e
    rw [Nat.mul_succ,Nat.add_comm]
    exact l.then (ih (h.keep e) u w ok.2)

theorem one (h : Start x j q (c::w)) : Holds x (j-↑(size c)) (ticks c q) := by
  have s := h.tape
  rw [Tape] at s
  have u := s.2.stable
  obtain ⟨r,l⟩ := u.2
  have b := s.1.append (m:=16) (b:=trit.state q) (by rw [Int.sub_add_cancel];exact h.reg)
  cases c with
  | op c => exact during u l (Dial.join l b) (Weighted.gates r c q)
  | slot k d => exact during u l (Dial.join l b) (plain r k d q)

theorem whole (p : Program) (h : Start x j q (p++w)) :
    Holds x (j-↑(cells p)) (time p q) := by
  induction p generalizing x j q with
  | nil =>
    refine ⟨Nat.dvd_zero _,?_⟩
    intro m l
    rw [show 12*m=0 by rw [time] at l;omega,Ruler.origin]
    exact fun _ _=>rfl
  | cons a p ih =>
    rw [List.cons_append] at h
    rw [cells,time,show j-↑(size a+cells p:Nat)=j-↑(size a)-↑(cells p) by omega]
    exact ((one h).part (by omega)).then (ih h.step)

theorem Holds.clock (h : Holds x j (12*t)) (p : Border x j) : Clock x j t := by
  intro k l i e
  rw [h.keep k (by omega) _ (by omega),p _ e]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
