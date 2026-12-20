import Rule30.TrackSpoolSpindleAxleBankRun

/-!
A reusable physical command with a one-cell control inside the flight.
The left continuation need only have one of the three weighted seams
and be steady beyond it. A command may use any number of sites.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Packet (Has trit)
open Weighted (Q seam chunk verifyWidth)
open Plan.Packed (join)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

def Below (x y : Row) (j : Int) := ∀i,i<j → x i=y i

def Stable (x : Row) (j : Int) :=
  Weighted.Steady x j ∧ ∃r,Has x (j-24) 24 (seam r)

variable {x y z : Row} {j : Int} {a n b s k t : Nat}

theorem Below.trans (h : Below x y j) (l : Below y z j) : Below x z j :=
  fun _ r => (h _ r).trans (l _ r)

theorem Below.part (h : Below x y j) {i : Int} (l : i≤j) : Below x y i :=
  fun r g => h r (by omega)

theorem Stable.keep (h : Stable x j) (e : Below y x j) : Stable y j := by
  obtain ⟨r,u⟩ := h.2
  refine ⟨?_,r,?_⟩
  · intro i l
    rw [e _ (by omega),←h.1 _ l]
    apply light_cone
    intro p _ g
    exact e _ (by omega)
  intro i l
  rw [e _ (by omega),u i l]

theorem shift (h : Has (run x t) (j+t) n a) : Has (frame x t) j n a := by
  intro i l
  rw [h i l,frame]
  congr 1
  omega

theorem clip (h : Has x j n a) (r : Nat) (l : 0<(chunk n a r).1) :
    Has (frame x (3*r)) j (chunk n a r).1 (chunk n a r).2 :=
  shift (Weighted.chunk_sound h r l)

theorem advance (h : Has x j n a) (r : Nat) (l : b+2*r≤n) :
    Has (frame x r) j b (Packet.evolve a r) := shift (h.after r l)

theorem pass (h : Stable x j) (last : Has x (j-24) 24 s) (i : Has x (j-24) n a)
    (ok : verifyWidth k s b n a t=true) :
    Below (frame x (12*t)) x j ∧ Has (frame x (12*t)) j k b := by
  induction t generalizing x n a with
  | zero =>
    simp only [verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have u := (Has.split (n:=24) (m:=k) (i.replace ok.1 ok.2)).2
    rw [show j-24+↑(24:Nat)=j by omega] at u
    simpa [Ruler.origin,Below] using And.intro (show Below x x j from fun _ _ => rfl) u
  | succ t ih =>
    simp only [verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have w := clip i 4 (by have := ok.1.1;omega)
    have a' := w.replace ok.1.1 ok.1.2
    have e : Below (frame x 12) x j := by
      intro r l
      by_cases d : r<j-24
      · exact h.1 r d
      have q := (a' (r-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rw [show j-24+↑(r-(j-24)).toNat=r by omega] at q
      exact q
    have u := ih (h.keep e) a' w ok.2
    rw [Nat.mul_succ,Nat.add_comm,Ruler.add]
    exact ⟨u.1.trans e,u.2⟩

theorem join (h : Has x (j-24) 24 s) (u : Has x j n a) :
    Has x (j-24) (24+n) (Plan.Packed.join 1 24 s a) :=
  h.append (by rw [show j-24+↑(24:Nat)=j by omega];exact u)

end Rule30.TrackSpool.Spindle.Axle.Dial
