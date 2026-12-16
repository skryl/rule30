import Rule30.TrackChimeBeat

/-! A 2^20-tick stationary update with a fixed physical alarm.
Only the bridge is long enough to admit the alarm. Shorter turns
are excluded by the zero delimiter at the next turn. -/
namespace Rule30.TrackChime.Beat
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Beacon (Blank)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

def slot (h : Kind) (r q : Pin) (y : Row) :=
  Gate.issue ((Bridge.compile (table h r q)).tape (Sequence.lay pad y))

variable {h : Kind} {r q : Pin} {x y : Row} {i : Nibble} {s : State}
variable {n t : Nat} {z : Receiver}

theorem same (h : Kind) (r q : Pin) {j : Int} (a : j<0)
    (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    slot h r q x j=slot h r q y j := by
  apply Gate.same a
  intro u p b
  apply (Bridge.compile (table h r q)).same b
  intro v d c
  apply Sequence.same pad c
  intro k e f
  rw [cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem step (g : Ready x (slot h r q y) (encode r s)) :
    Ready (run x 1048576) y (encode q (touch h r s (Gate.sample x))) := by
  have a := Gate.returned g (valid r s)
  have d := Bridge.update (table h r q) a
  have b := Sequence.send d
  rw [←run_add,←run_add,update,cost] at b
  exact b

theorem empty (g : Ready x (route z n y) i) (a : 148≤n) : Blank x := by
  have e : Beacon.Long.Frame 1 x (2162+9*n) i :=
    Beacon.Long.standard g a (by unfold Beacon.Long.length;omega) (by omega) (by omega)
  exact e.blank

theorem blank (g : Ready x (slot h r q y) i) : Blank x :=
  empty (z:=Gate.plate) (n:=1041) (y:=(Bridge.compile (table h r q)).tape
    (Sequence.lay pad y)) g (by decide)

theorem short {k : Nat} (g : Ready x ((command k).tape y) i) : Blank x :=
  empty (z:=reader) (n:=distance k) (y:=supply (carry k y)) g (far k)

def brief (c : Command) := c.cost≤146940 ∧
  ∀{x y : Row} {i : Nibble},Ready x (c.tape y) i → Blank x

theorem tiny (c : Command) (m : c∈pad) : brief c := by
  simp only [pad,waits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> exact ⟨by decide,short⟩

theorem silent {cs : List Command} (m : ∀c,c∈cs → brief c)
    (g : Ready x (Sequence.lay cs y) i) (b : Blank (run x (Sequence.size cs)))
    (dense : Bool) :
    Blank x ∧ ∀u,u<Sequence.size cs → ¬test count dense x u := by
  induction cs generalizing x i with
  | nil => exact ⟨b,fun _ a => False.elim (Nat.not_lt_zero _ a)⟩
  | cons c cs ih =>
    rw [Sequence.size,run_add] at b
    rw [Sequence.lay] at g
    obtain ⟨d,a⟩ := m c List.mem_cons_self
    obtain ⟨p,f⟩ := ih (fun _ v => m _ (List.mem_cons_of_mem c v)) (c.send g) b
    refine ⟨a g,?_⟩
    intro u l v
    by_cases e : u<c.cost
    · exact Beacon.Long.gap v e (by unfold count;omega) p
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [Sequence.size] at l
    rw [Beacon.Long.shift] at v
    exact f t (by omega) v

theorem detector (g : Ready x (slot h r q y) (encode r s)) (b : Blank (run x 1048576))
    (dense : Bool) (a : t<1048576) :
    test count dense x t ↔ s=4 ∧ t=15163 := by
  have u := Gate.returned g (valid r s)
  have d := Bridge.update (table h r q) u
  have f := Beacon.Long.complete (table h r q) u
  change Beacon.Long.Frame count (run x 13054) 541678 (Gate.result (encode r s) (Gate.sample x)) at f
  have e := silent tiny d (by rw [←run_add,←run_add,cost]; exact b) dense
  by_cases j : t<13054
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,flag]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [cost];omega)) (by omega)

end Rule30.TrackChime.Beat
