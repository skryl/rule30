import Rule30.Crossing.EchoPhysical

/-!
A fixed example. Three instructions route the current result to both
bits, the early control alone or the late bit alone. The fourth sends
its complement to both bits. Repeating this sequence twice restores the
starting pair. All four states occur in each eight-gate group.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path.Orbit
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def a : Table := ((false,false),(true,true))
def b : Table := ((false,true),(true,true))
def c : Table := ((true,false),(true,true))
def d : Table := ((true,true),(false,false))

def unit := [a,b,c,d,a,b,c,d]

def startPair (v : Bool) : Pair := (v,v)
def initial (v : Bool) := start (startPair v) unit

theorem pos : 0 < unit.length := by decide

theorem good : Injective unit := by
  intro p h
  simp only [unit,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst p <;> unfold Distinct <;> decide

theorem again (v : Bool) : execute (startPair v) unit = startPair v := by
  cases v <;> decide +kernel

theorem repeated (v : Bool) (n : Nat) :
    execute (startPair v) (copies unit n) = startPair v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,append,again,ih]

theorem covers (v : Bool) (s : Pair) : ∃ j : Fin 8,
    execute (startPair v) (unit.take j.val) = s := by
  obtain ⟨l,r⟩ := s
  let j : Fin 8 := if v then
      (if l then (if r then 0 else 3) else (if r then 6 else 1))
    else (if l then (if r then 1 else 7) else (if r then 2 else 0))
  refine ⟨j,?_⟩
  unfold j
  cases v <;> cases l <;> cases r <;> decide +kernel

theorem ordinary (v : Bool) (n : Nat) :
    Acting (stage (initial v) (8*n)) (startPair v) unit (field unit) := by
  have z := each (startPair v) unit pos n
  rw [repeated,show unit.length=8 by decide] at z
  exact z

theorem fixed :
    ∃ u period : Nat, 0 < period ∧ ∀ v : Bool,
      (∀ i : Int, i ≤ -(u:Int) → initial v (i-period) = initial v i ∧ initial v i = field unit i) ∧
      (∀ i : Int, 13<i → initial v i=false) := by
  obtain ⟨u,m,lo,h⟩ := tails pos
  exact ⟨u,m,lo,fun v => h (startPair v)⟩

theorem effect (v : Bool) (n : Nat) (as bs rs : List Table) (p : Table)
    (eq : copies unit n = as ++ p::(bs++rs)) :
    let x := stage (initial v) as.length
    let t := execute (startPair v) as
    let u := stage (select x t p false) bs.length
    let w := stage (select x t p true) bs.length
    edit x (value t ^^ false) false 0 = false ∧ edit x (value t ^^ true) false 0 = true ∧
    Same u w 0 ∧ second u 0 ≠ second w 0 :=
  (all_later (startPair v) pos good n as bs rs p eq).2

def span (k : Nat) := 14+960*(k+1)
def gap (k : Nat) := 2^(span k)
def slot : Nat → Nat
  | 0 => 0
  | i+1 => slot i+gap (slot i)
def ray (i : Nat) : Int := -960*slot i
def tick (n : Nat) := 600*slot n
def view (x : Row) (n i : Nat) := atSite (front x (tick n)) (ray i)

variable {i n : Nat}

theorem order (le : i ≤ n) : slot i ≤ slot n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [slot];omega

theorem apart (lt : i < n) : ray n+13 < ray i-960 := by
  have z := order lt
  have e : 2 ≤ gap (slot i) := by
    exact Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤span (slot i) by unfold span;omega)
  rw [slot] at z
  unfold ray;omega

theorem divides (le : i ≤ n) : gap (slot i) ∣ 600*(slot n-slot i) := by
  induction le with
  | refl => simp
  | @step n le ih =>
    have lt := order le
    have z : gap (slot i) ∣ gap (slot n) := Nat.pow_dvd_pow 2 (by unfold span;omega)
    rw [slot,show slot n+gap (slot n)-slot i=slot n-slot i+gap (slot n) by omega,Nat.mul_add]
    exact Nat.dvd_add ih (Nat.dvd_trans z (Nat.dvd_mul_left _ _))

theorem aligned (v : Bool) (le : i ≤ n) (t : Nat) (j : Int) (lo : (t:Int)-960≤j) :
    run (view (initial v) n i) t j = run (view (initial v) i i) t j := by
  let x := initial v
  obtain ⟨k,h⟩ := divides le
  have lt := order le
  have once (r : Nat) : front x (r+gap (slot i)) (ray i+(j-t)) =
      front x r (ray i+(j-t)) := by
    have eq (u : Nat) : Cascade.frame x 13 u (13-(ray i+(j-t))) =
        front x u (ray i+(j-t)) := by rw [Cascade.frame,front];congr 1;omega
    rw [←eq,←eq]
    exact Cascade.prefix_period x 13 (right _ _) (span (slot i)) r _ (by unfold span ray;omega)
  have q (m : Nat) : front x (tick i+t+gap (slot i)*m) (ray i+(j-t)) =
      front x (tick i+t) (ray i+(j-t)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,once,ih]
  have e := q k
  rw [←h,show tick i+t+600*(slot n-slot i)=tick n+t by unfold tick;omega] at e
  have z (m : Nat) : run (view x m i) t j =
      front x (tick m+t) (ray i+(j-t)) := by
    have r : run (view x m i) t j = front (view x m i) t (j-t) := by
      rw [front,Int.sub_add_cancel]
    rw [r,view,Connect.local_eq,←combine,atSite]
  exact (z n).trans (e.trans (z i).symm)

theorem at_start (v : Bool) (i : Nat) :
    Acting (view (initial v) i i) (startPair v) unit (field unit) := by
  have z := ordinary v (slot i)
  have e : stage (initial v) (8*slot i) = view (initial v) i i := by
    rw [stage,view,ray,tick,show 75*(8*slot i)=600*slot i by omega]
    rw [show -(120:Int)*↑(8*slot i)= -960*↑(slot i) by omega]
  rw [e] at z
  exact z

/-- At one common start tick, arbitrarily many disjoint eight-gate
windows contain all their writes, transfers, new preloads and new
gate outputs. A later start retains every earlier window. -/
theorem growing (v : Bool) (le : i ≤ n) (as bs : List Table) (p : Table)
    (eq : unit=as++p::bs) :
    let s := execute (startPair v) as
    Samples (view (initial v) n i) as.length s (step s p) := by
  have h : Acting (view (initial v) i i) (startPair v) (as++p::bs) (field unit) := by
    rw [←eq];exact at_start v i
  have z := (Acting.reach as h).near.physical
  have len : as.length<8 := by
    have e : unit.length=8 := by decide
    rw [eq,List.length_append,List.length_cons] at e
    omega
  dsimp only [Samples]
  simp (disch:=omega) only [aligned v le]
  exact z

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path.Orbit
