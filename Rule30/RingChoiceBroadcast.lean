import Rule30.RingChoicePhase
import Rule30.RingPhysical

/-!
From a translated single live cell, one common schedule for each k
broadcasts any k-bit word. At late enough epochs it appears on as many
equally spaced rays as desired. The position of the initial cell is
the only part of the installation that depends on the word.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3000000

noncomputable section

def shift (s : Source) (u : Nat) : Row := fun i => row s.body (i-↑(3*u))
def signal (x : Row) (i : Nat) (t : Nat) := run x t (↑t-↑i)

theorem shifted (s : Source) (u t : Nat) (i : Int) :
    run (shift s u) t i=run (row s.body) t (i-↑(3*u)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem one (u : Nat) (i : Int) : shift single u i=decide (i=↑(3*u)) := by
  unfold shift row
  change (if _ then false else spike _)=_
  split
  · rw [decide_eq_false (by omega)]
  rw [spike]
  exact decide_eq_decide.mpr (by omega)

structure Port (s : Source) (k : Nat) where
  site : Nat
  enough : boundary s (12*k)≤site
  stages : List Nat
  sub : stages.Sublist (List.range (12*k))
  width : stages.length=k
  covers : Free (probe s site) (2^(12*k)) stages

theorem existsPort (s : Source) (k : Nat) (p : 0<k) : Nonempty (Port s k) := by
  obtain ⟨a,h,_,l,b,c,d⟩ := assign s k p _ (Nat.le_refl _)
  exact ⟨a,h,l,b,c,d⟩

namespace Port
variable {s : Source} {k : Nat} (g : Port s k)

def location (r : Nat) := g.site+stride (12*k)*r
def horizon (r : Nat) := g.location (r+1)+3+s.stage (12*k)
def lag (j : Nat) := 2+(s.stage j+1)
def schedule (d : Nat) := g.stages.reverse.map fun j => date d (lag (s:=s) j)

theorem width_eq (d : Nat) : (g.schedule d).length=k := by
  simp [schedule,g.width]

theorem limit {j : Nat} (h : j∈g.stages) : j<12*k := List.mem_range.mp (g.sub.subset h)

theorem lag_bound {r d j : Nat} (h : g.horizon r≤d) (l : j∈g.stages) :
    lag (s:=s) j≤d := by
  have v := early s (Nat.le_of_lt (g.limit l))
  unfold lag
  unfold horizon at h
  omega

theorem order {r d : Nat} (h : g.horizon r≤d) :
    (g.schedule d).Pairwise (·<·) := by
  rw [schedule,List.pairwise_map,List.pairwise_reverse]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range.sublist g.sub)
  intro i j a _ e
  have u := g.lag_bound h a
  have f := Nat.lt_two_pow_self (n:=d)
  have v := Nat.lt_of_lt_of_le (later s i) (early s e)
  apply Nat.sub_lt_sub_left (by omega)
  unfold lag
  omega

theorem hear {r d u j : Nat} (h : g.horizon r≤d) (hu : u<2^(12*k))
    (l : j∈g.stages) :
    signal (shift s u) (g.location r) (date d (lag (s:=s) j))=probe s g.site u j := by
  let t := date d (lag (s:=s) j)
  have b : g.location r+3*u<d := by
    unfold horizon location stride at h
    unfold location stride
    rw [Nat.mul_succ] at h
    omega
  have f := observe s.body d _ _ (g.lag_bound h l) b
  have w := (period s g.site _ j g.enough (g.limit l)).multiple r
    (g.site+3*u) (by omega)
  rw [signal,shifted,show ↑t-↑(g.location r)-↑(3*u:Nat)=
    (0+↑t-↑(g.location r+3*u):Int) by omega]
  change atTime s.body _ (g.location r+3*u)=_
  rw [f,show g.location r+3*u=g.site+3*u+stride (12*k)*r by unfold location;omega]
  exact w

theorem broadcast (w : Word) (l : w.length=k) :
    ∃ u<2^(12*k), ∀ r d,g.horizon r≤d →
      (g.schedule d).map (signal (shift s u) (g.location r))=w := by
  obtain ⟨u,p,z⟩ := g.covers w.reverse (by simp [g.width,l])
  refine ⟨u,p,fun r d h => ?_⟩
  rw [schedule,List.map_map,List.map_reverse]
  have v : g.stages.map ((signal (shift s u) (g.location r)) ∘
      (fun j => date d (lag (s:=s) j)))=w.reverse := by
    rw [←z]
    exact List.map_congr_left (fun _ e => g.hear h p e)
  rw [v,List.reverse_reverse]

theorem copies (w : Word) (l : w.length=k) :
    ∃ u<2^(12*k), ∀ r d,g.horizon r≤d →
      (g.schedule d).Pairwise (·<·) ∧
      ∀ i≤r,(g.schedule d).map (signal (shift s u) (g.location i))=w := by
  obtain ⟨u,p,v⟩ := g.broadcast w l
  refine ⟨u,p,fun r d h => ⟨g.order h,fun i t => v i d (Nat.le_trans ?_ h)⟩⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right t 1)) _) _) _

end Port

end
end Rule30.RingChoice
