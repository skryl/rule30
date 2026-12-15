import Rule30.ForwardLoomFunnelRun

/-! A reader-only characterization by ordinary raw commands.
No assigned source ages occur in the route predicate. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock)

def route (c : Clock) : Nat → Nat → Prop
  | 0,n => n=0
  | i+1,n => ∃r t,route c i r ∧ c.RawMove (Fast.shape program) (c.row r) t ∧ n=r+t

def issues (c : Clock) := ∃i n k,route c i n ∧ c.parse (c.row n) k packet=true

variable (xs : Word) (v : Bool)

theorem routeTime (i n : Nat) : route (reader xs v) i n ↔
    Flare.Focus.Path.live program (words xs v) i ∧ n=stamp xs v i := by
  induction i generalizing n with
  | zero =>
    rw [route]
    have h : stamp xs v 0=0 := Nat.sub_self _
    rw [h]
    exact (and_iff_right (fun j l => False.elim (Nat.not_lt_zero j l))).symm
  | succ i ih =>
    rw [route]
    constructor
    · rintro ⟨r,t,a,g,rfl⟩
      obtain ⟨h,rfl⟩ := (ih r).mp a
      have u : (reader xs v).State (stage xs v i) (stamp xs v i) :=
        ⟨3*i,Flare.Focus.Path.reaches h⟩
      have l := ((reader xs v).rawTransition (loaded xs v) u).1.mp ⟨_,g⟩
      obtain ⟨d,_,q,b,_⟩ := (step xs v l h).2.2
      rw [(q t).mp g]
      exact ⟨fun j e => if k : j<i then h j k else by rw [show j=i by omega];exact l,b⟩
    rintro ⟨h,rfl⟩
    have f : Flare.Focus.Path.live program (words xs v) i := fun j l => h j (by omega)
    obtain ⟨t,_,q,b,_⟩ := (step xs v (i:=i) (h i (by omega)) f).2.2
    exact ⟨_,_,(ih _).mpr ⟨f,rfl⟩,(q t).mpr rfl,b.symm⟩

theorem issued : issues (reader xs v) ↔ v=true := by
  constructor
  · rintro ⟨i,n,k,a,b⟩
    obtain ⟨h,rfl⟩ := (routeTime xs v _ _).mp a
    have q := ((decode xs v h k packet).mp b).2
    apply (writes xs v).mp
    exact ⟨i,show written (stage xs v i) by rw [written,←q];rfl⟩
  rintro rfl
  refine ⟨_,_,3*(size xs.length+1),(routeTime xs true _ _).mpr ⟨active xs,rfl⟩,?_⟩
  exact (decode xs true (active xs) (3*(size xs.length+1)) _).mpr
    ⟨rfl,by rw [generated];rfl⟩

end Rule30.ForwardLoom.Funnel
