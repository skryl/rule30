import Rule30.TraceShiftTails

/-!
Two rows agreeing sufficiently far west cannot each regenerate
their own complete response at a lower ray, with the same delay,
while disagreeing on the response. The proof only needs finitely
many matching ticks following the discrepancy.
-/
namespace Rule30.TraceShift
open Diagonal.Packets.Spatial (Repeats)
open Ruler (frame)

def Returns (x : Row) (a : Int) (d t n : Nat) :=
  ∀ i≤a, frame x (n+t) i=frame x n (i+d)

def reach (d t : Nat) := 2^max (2*t) d

variable {x y : Row} {a : Int} {d t n : Nat}

theorem Returns.bound (f : Returns x a d t n) (h : 0<d) :
    Repeats (frame x n) a (reach d t) := by
  have u (i : Int) (l : i≤a) : frame (frame x n) t i=frame (frame x n) 0 (i+d) := by
    rw [←Ruler.add,Ruler.origin]
    exact f i l
  simpa only [Nat.mul_zero,Nat.add_zero] using (ClockRecurrence.window h u).repeats

theorem follow (i : Int) (l : i≤a+d) (m : Nat)
    (g : ∀ k<m, Returns x a d t (n+k*t)) :
    frame x (n+m*t) (i-↑(m*d:Nat))=frame x n i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,g _ (by omega) _ (by
      rw [Int.natCast_add];omega),Int.natCast_add,show i-(↑(m*d:Nat)+↑d)+↑d=i-↑(m*d:Nat) by omega]
    exact ih (fun k hk => g k (by omega))

theorem Together.equal (w : Together x y) (h : 0<d) (i : Int) (l : i≤a+d)
    (m : Nat) (fit : reach d t + d ≤ m*d)
    (g : ∀ k≤m, Returns x a d t (n+k*t)) (f : ∀ k≤m, Returns y a d t (n+k*t)) :
    frame x n i=frame y n i := by
  have r := (w.at_time (n+m*t)).shared ((g m (by omega)).bound h)
    ((f m (by omega)).bound h) (i-↑(m*d:Nat)) (by omega)
  rwa [follow i l m (fun k l => g k (by omega)),
    follow i l m (fun k l => f k (by omega))] at r

theorem Together.all (w : Together x y) (h : 0<d)
    (g : ∀ k, Returns x a d t k) (f : ∀ k, Returns y a d t k)
    (n : Nat) (i : Int) (l : i≤a+d) : frame x n i=frame y n i :=
  w.equal h i l (reach d t + d) (Nat.le_mul_of_pos_right _ h)
    (fun _ _ => g _) (fun _ _ => f _)

end Rule30.TraceShift
