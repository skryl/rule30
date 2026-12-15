import Rule30.TwoReachDwellBound
import Rule30.TwoReachDwellCount

/-!
A bound independent of both operand values and of the horizon on
the total number of high commands. The potentially unbounded part
of the tape is the distance between occupied command positions.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (State Table Label)
open Barrington (Pin Script compile Cycle)
open Barrington.Uniform (lift)
open Paths (Path)
open Feedback.Five.Serial (words)
variable {m n t : Nat}

def width (m : Nat) := 2*unit m+18
def allowance (m : Nat) := Pool.choices m^(m+1)*width m

private theorem same_length (f : Pulse.Five.Formula (Paths.Atom m)) (cyc : Cycle) (b : Bool) :
    (compile (lift f) cyc b).length=(compile f cyc b).length := by
  induction f generalizing cyc b with
  | zero | atom => cases cyc <;> cases b <;> rfl
  | neg f ih => exact ih _ _
  | both f g ih jh =>
    simp only [lift,compile,List.length_append,ih,jh]
    cases cyc <;> cases b <;> rfl

theorem slot_size {q : Label m} {w : Path m} (h : w∈Global.batchAt t m q) :
    (slot m q w).length≤width m := by
  rw [Global.batchAt] at h
  split at h
  next =>
    obtain ⟨_,g,v⟩ := member h
    have e (cyc : Cycle) : (compile (lift (term q w)) cyc false).length≤unit m := by
      rw [same_length]
      have f := contribution_size g cyc
      rwa [contribution,if_pos v] at f
    have r : (Global.clause m q w .a).length≤2*unit m+10 := by
      simp only [Global.clause,Global.query,if_pos v,compile,List.length_append]
      change 5+(compile (lift (term q w)) .bi false).length+5+
        (compile (lift (term q w)) .b false).length+0≤_
      have := e .bi
      have := e .b
      omega
    simp only [slot,List.length_map,List.length_append,List.length_replicate,pad,width]
    omega
  contradiction

private theorem select {α β : Type} (p : β → Bool) (l : List α) (h : l.Nodup)
    (v : α → List β) (q : α) (off : ∀ a, a≠q → (v a).countP p=0) :
    (l.flatMap v).countP p≤(v q).countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨miss,d⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.countP_append]
    by_cases e : a=q
    · subst a
      have z : (l.flatMap v).countP p=0 := by
        apply List.countP_eq_zero.mpr
        intro x u
        obtain ⟨b,f,g⟩ := List.mem_flatMap.mp u
        exact List.countP_eq_zero.mp (off b (fun r => miss (r ▸ f))) x g
      rw [z,Nat.add_zero]
      exact Nat.le_refl _
    rw [off a e,Nat.zero_add]
    exact ih d

variable (p : Table m) (s : State m)

theorem live_slot {q : Label n} {w : Path n} {pin : Pin Tag} (u : pin∈slot n q w)
    (v : read p s pin=true) : enabled s n q w=true := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
  exact (Bool.and_eq_true _ _).mp v |>.1

private theorem active_count (t : Nat) :
    (body t).countP (read p s) ≤
      (Global.batchAt t m s.pc).countP (enabled s m s.pc)*width m := by
  unfold body
  apply Nat.le_trans (select _ _ List.nodup_range _ m ?_)
  · apply Nat.le_trans (select _ _ (Unique.labels_distinct _) _ s.pc ?_)
    · suffices ∀ ws : List (Path m), (∀ w∈ws, w∈Global.batchAt t m s.pc) →
          (ws.flatMap (slot m s.pc)).countP (read p s)≤
            ws.countP (enabled s m s.pc)*width m from this _ (fun _ g => g)
      intro ws
      induction ws with
      | nil => simp
      | cons w u ih =>
        intro e
        have v := ih fun a h => e a (List.mem_cons_of_mem w h)
        rw [List.flatMap_cons,List.countP_append,List.countP_cons,Nat.add_mul]
        split
        · have := Nat.le_trans (List.countP_le_length (p:=read p s)) (slot_size (e w List.mem_cons_self))
          rw [Nat.one_mul];omega
        next g =>
          have z : (slot m s.pc w).countP (read p s)=0 :=
            List.countP_eq_zero.mpr fun _ f a => g (live_slot p s f a)
          rw [z,Nat.zero_add,Nat.zero_mul,Nat.add_zero]
          exact v
    intro q g
    apply List.countP_eq_zero.mpr
    intro x u v
    obtain ⟨w,_,d⟩ := List.mem_flatMap.mp u
    have r := live_slot p s d v
    simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at r
    exact g (Fin.ext r.1.1.2)
  intro n g
  apply List.countP_eq_zero.mpr
  intro x u v
  obtain ⟨q,_,w,_,d⟩ := (show ∃ q∈Paths.labels n, ∃ w∈Global.batchAt t n q,
      x∈slot n q w by simpa only [List.mem_flatMap] using u)
  have r := live_slot p s d v
  simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at r
  exact g r.1.1.1

private def bill (d : Nat) :=
  (Global.prior s.pc (Global.seen d m)).countP (enabled s m s.pc)*width m

private theorem cost_step (t : Nat) :
    bill s t+(stages t).countP (read p s)≤bill s (t+1) := by
  have e := active_count p s t
  have h (k : Nat) : Global.prior s.pc (k+1)=Global.prior s.pc k++batch s.pc k := by
    cases k <;> rfl
  simp only [bill,Global.seen_step,stages,List.countP_append,read,List.countP_cons,
    List.countP_nil,if_false,Bool.false_eq_true,Nat.add_zero]
  rw [Global.batchAt] at e
  split
  next g =>
    rw [if_pos g] at e
    rw [h,List.countP_append,Nat.add_mul]
    exact Nat.add_le_add_left e _
  next g =>
    rw [if_neg g,List.countP_nil,Nat.zero_mul] at e
    omega

theorem budget (t : Nat) : (words (feed p s) (Flow.count stages t)).countP id≤allowance m := by
  rw [aligned,List.countP_map]
  change (Flow.series stages t).countP (read p s)≤_
  refine Nat.le_trans (show (Flow.series stages t).countP (read p s)≤bill s (t+1) from ?_) ?_
  · induction t with
    | zero =>
      have g := cost_step p s 0
      rw [Flow.series,List.countP_append,show Flow.mark.countP (read p s)=0 by rfl]
      omega
    | succ t ih =>
      have g := cost_step p s (t+1)
      rw [Flow.series,List.countP_append,List.countP_append,
        show Flow.mark.countP (read p s)=0 by rfl]
      omega
  unfold bill allowance
  apply Nat.mul_le_mul_right
  rw [List.countP_eq_length_filter]
  cases Global.seen (t+1) m with
  | zero => exact Nat.zero_le _
  | succ h => exact batch_bound s h

theorem all_prefixes (k : Nat) : (words (feed p s) k).countP id≤allowance m := by
  have b := Flow.bound stages k
  have g := budget p s k
  have e := Dense.words_join (feed p s) k (Flow.count stages k-k)
  rw [show k+(Flow.count stages k-k)=Flow.count stages k by omega] at e
  rw [e,List.countP_append] at g
  omega

end Rule30.Two.Reach.First.Resident
