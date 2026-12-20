import Rule30.HiddenFollowPair
import Rule30.HiddenTilePaceCold

/-!
The eastern edge of a passive block clocks the block below until
arrival. The output is another standard seam with no constraint
on higher rays. This makes the passage composable without edits.
-/
namespace Rule30.HiddenFollow.Pair
open HiddenTile
open Ruler (frame)

def Quiet (x : Row) (j : Int) (t : Nat) :=
  ∀r<t,Strip (frame x r) j 2 (clock false r%4)
def Wave (x : Row) (j : Int) (t : Nat) :=
  Quiet x j t ∧ Relay.seam.On (frame x t) j ∧ t%17=0

def layer (n v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => tick (2^n*(clock false t%4)+layer n v t)%2^n

def Cycle (n v : Nat) : Prop :=
  2≤n ∧ layer n v 17=v ∧
    ∀t : Fin 17,layer n v t.val<2^n ∧ layer n v t.val%4=clock false t.val%4

instance (n v : Nat) : Decidable (Cycle n v) := by unfold Cycle;infer_instance

def Pass (n v d : Nat) :=
  Cycle n v ∧ ∀{x : Row} {j : Int}, Strip x j n v → Relay.seam.On x (j+↑n) → Wave x j d

variable {x : Row} {j : Int} {t n v m u d e : Nat} {b : Bool}

theorem Cycle.loop (h : Cycle n v) (r : Nat) : layer n v (17+r)=layer n v r := by
  induction r with
  | zero => exact h.2.1
  | succ r ih =>
    rw [←Nat.add_assoc,layer,layer,ih,clock,clock,show (17+r)%17=r%17 by omega]

theorem Cycle.reduce (h : Cycle n v) (r : Nat) : layer n v r=layer n v (r%17) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases l : r<17
    · rw [Nat.mod_eq_of_lt l]
    have y := ih (r-17) (by omega)
    rwa [←h.loop,Nat.add_sub_of_le (by omega),show (r-17)%17=r%17 by omega] at y

theorem Cycle.parts (h : Cycle n v) (r : Nat) :
    layer n v r<2^n ∧ layer n v r%4=clock false r%4 := by
  rw [h.reduce]
  have z := h.2.2 ⟨r%17,by omega⟩
  dsimp only [clock] at z
  rwa [Nat.mod_mod] at z

theorem Cycle.initial (h : Cycle n v) : v<2^n := (h.parts 0).1

theorem Cycle.step (h : Cycle n v) (w : Strip (frame x t) j n (layer n v t))
    (q : Strip (frame x t) (j+↑n) 2 (clock false t%4)) :
    Strip (frame x (t+1)) j n (layer n v (t+1)) := by
  have z := Pace.join (j:=j+↑n) (l:=n) (by rwa [Int.add_sub_cancel]) q (h.parts t).1
  rw [Int.add_sub_cancel] at z
  exact z.next.trim (by omega) rfl

theorem Cycle.still (h : Cycle n v) (s : Strip x j n v)
    (q : Quiet x (j+↑n) t) : Strip (frame x t) j n (layer n v t) := by
  induction t with
  | zero => rw [Ruler.origin];exact s
  | succ t ih => exact h.step (ih (fun i l => q i (by omega))) (q t (by omega))

theorem Cycle.wait (h : Cycle n v) (s : Strip x j n v)
    (q : Quiet x (j+↑n) t) : Quiet x j t := by
  intro r l
  exact (h.still s (t:=r) (fun i e => q i (by omega))).trim h.1 (h.parts r).2

theorem Pass.relay (h : Pass n v d) (s : Strip x j n v) (g : Wave x (j+↑n) t) :
    Wave x j (t+d) := by
  have y := h.1.still s g.1
  rw [h.1.reduce,g.2.2,layer] at y
  obtain ⟨w,b,e⟩ := h.2 y g.2.1
  rw [←Ruler.add] at b
  refine ⟨?_,b,by have := g.2.2;omega⟩
  intro r l
  by_cases a : r<t
  · exact h.1.wait s g.1 r a
  have z := w (r-t) (by omega)
  rwa [←Ruler.add, Nat.add_sub_of_le (by omega),clock,
    show (r-t)%17=r%17 by have := g.2.2;omega] at z

theorem split (s : Strip x j (n+m) (2^n*u+v)) (l : v<2^n) :
    Strip x j n v ∧ Strip x (j+↑n) m u := by
  constructor
  · intro i a
    rw [s i (by omega),Nat.testBit_two_pow_mul_add _ l,if_pos a]
  intro i a
  rw [show j+↑n+↑i=j+↑(n+i:Nat) by omega,s _ (by omega),Nat.testBit_two_pow_mul_add _ l,
    if_neg (by omega),Nat.add_sub_cancel_left]

theorem Pass.both (h : Pass n v d) (g : Pass m u e)
    (p : Cycle (n+m) (2^n*u+v)) : Pass (n+m) (2^n*u+v) (e+d) := by
  refine ⟨p,fun s f => ?_⟩
  obtain ⟨a,c⟩ := split s h.1.initial
  rw [Int.natCast_add,←Int.add_assoc] at f
  exact h.relay a (g.2 c f)

theorem Good.passes {T : Nat → Band} (g : Good b T) : Pass 234 (pattern false b) 204 := by
  have h : ∀b,Cycle 234 (pattern false b) := by decide +kernel
  refine ⟨h b,?_⟩
  intro x j s q
  have go (i : Nat) (l : i≤204) : (T i).On (frame x i) j := by
    induction i with
    | zero =>
      rw [Ruler.origin]
      obtain ⟨i,l,w⟩ := q
      have u := Pace.join (j:=j+↑(234:Nat)) (l:=234) (by rwa [Int.add_sub_cancel])
        w (bound false b)
      obtain ⟨a,c,d⟩ := g.1 ⟨i,l⟩
      dsimp only at a c d
      rw [Int.add_sub_cancel,←c,←d] at u
      exact ⟨i,a,u⟩
    | succ t ih =>
      obtain ⟨i,z,r⟩ := ih (by omega)
      have v := List.all_eq_true.mp (g.2.1 ⟨t,l⟩) _ (List.mem_range.mpr z)
      rw [Band.test,Bool.and_eq_true] at v
      exact Band.sound v.2 r
  refine ⟨?_,?_,by decide⟩
  · intro t l
    obtain ⟨i,z,r⟩ := go t (by omega)
    have v := List.all_eq_true.mp (g.2.1 ⟨t,l⟩) _ (List.mem_range.mpr z)
    rw [Band.test,Bool.and_eq_true,decide_eq_true_eq] at v
    exact r.trim v.1.1 v.1.2
  obtain ⟨i,z,r⟩ := go 204 (by decide)
  obtain ⟨a,c,d⟩ := g.2.2 ⟨i,z⟩
  dsimp only at a c d
  rw [c,d] at r
  exact ⟨i,a,r⟩

end Rule30.HiddenFollow.Pair
