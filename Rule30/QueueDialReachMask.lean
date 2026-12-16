import Rule30.QueueDialReachAge

/-! A finite mask realizing the sharp cutoff on a dyadic clock with
blank east. Its width and reference pattern can depend on the target. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
open Fast (Clock)
open Ruler (frame)

variable (c : Clock) (j : Nat) (roof : Int)

def test (t : Nat) (x : Movie) :=
  (List.range (roof-c.tap j+1).toNat).all fun i =>
    x 0 (c.tap j+↑i)==frame c.x t (c.tap j+↑i)

theorem covered (t : Nat) : test c j roof t (movie c t)=true := by
  rw [test,List.all_eq_true]
  intro i _
  rw [beq_iff_eq]
  rfl

theorem finite {k : Nat} (p : c.P=2^k) (q : ∀i>roof,c.x i=false)
    (t : Nat) (h : t<slot c (j+1)) : first c (fun x => test c j roof t x=true) t := by
  refine ⟨covered ..,?_⟩
  intro s u g
  have e : same c.x (c.tap j) (s+(t-s)) s := by
    rw [Nat.add_sub_of_le (by omega : s≤t)]
    intro i l
    by_cases a : i≤roof
    · rw [test,List.all_eq_true] at g
      have r := g (i-c.tap j).toNat (List.mem_range.mpr (by omega))
      rw [show c.tap j+↑(i-c.tap j).toNat=i by omega,beq_iff_eq] at r
      exact r.symm
    have z (n : Nat) (i : Int) (l : roof<i) : frame c.x n i=false := by
      have h0 : ∀r≥roof+1,c.x r=(fun _ => false) r := fun r m => q _ (by omega)
      rw [Ruler.same h0 _ _ (by omega)]
      have h : run (fun _ => false) n=fun _ => false := by
        induction n with
        | zero => rfl
        | succ n ih => rw [run,ih];rfl
      rw [frame,h]
    rw [z _ _ (by omega),z _ _ (by omega)]
  have a := Nat.le_of_dvd (by omega : 0<t-s) ((exactGap c j p s (t-s)).mp e)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
