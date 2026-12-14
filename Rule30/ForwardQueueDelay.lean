import Rule30.ForwardQueueCausal
import Rule30.Cook

/-!
A sharp timing obstruction for the original Queue encoder. For the
one-rule program appending 1, even an arbitrary causal test of an
entire right half-line cannot announce the all-zero tape before the
last scheduled stationary sample. The calibrated observer is exact
at this earliest possible tick.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Queue (code panel launch repeatOne)
open CTS (Program initial next halted)
open Pulse (Word)

def zeros (n : Nat) := List.replicate n false

/-- The test may inspect every site at or to the right of its left
endpoint, with arbitrary memory of the observed history. -/
def Causal (site : Int) (test : Row → Nat → Prop) :=
  ∀ x y t, (∀ u≤t, ∀ i≥site, run x u i=run y u i) → test x t → test y t

def Sound (test : Row → Nat → Prop) :=
  ∀ w t, test ((code repeatOne).row w) t → Halts next CTS.halted (initial repeatOne w)

theorem extended (p : Program) (w : Word) :
    Rightmost ((code p).row (w++[false,true])) ((code p).row w)
      ((panel p).tap (3*w.length+2)) := by
  have u : launch 0 (w++[false,true])=launch 0 w+2^(3*w.length+2)*13 := by
    rw [Queue.added,Queue.limit,Nat.zero_add,Nat.pow_add,Nat.mul_assoc,Nat.add_comm]
    rfl
  rw [encoded,encoded,u]
  refine ⟨?_,(panel p).periodic _ _ _⟩
  rw [Turn.Panel.stride]
  simp

theorem arrival (p : Program) (w : Word) (site : Int)
    (e : (panel p).tap (3*w.length+2)≤site) :
    FirstAt ((code p).row (w++[false,true])) ((code p).row w) site
      (deadline (wire p site) w.length) := (extended p w).reaches e

theorem consumes (w : Word) :
    next (initial repeatOne (false::w))=initial repeatOne w := by
  simp [initial,next,repeatOne]

theorem empty (n : Nat) :
    CTS.halted (iterateSource next (initial repeatOne (zeros n)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,iterateSource,consumes]
    exact ih

theorem forever (n : Nat) :
    ¬Halts next CTS.halted (initial repeatOne (zeros n ++ [false,true])) := by
  induction n with
  | zero =>
    rintro ⟨m,h⟩
    cases m with
    | zero => contradiction
    | succ m => exact Queue.diverges ⟨m,h⟩
  | succ n ih =>
    rw [zeros,List.replicate_succ,List.cons_append]
    rintro ⟨m,h⟩
    cases m with
    | zero => contradiction
    | succ m =>
      rw [iterateSource,consumes] at h
      exact ih ⟨m,h⟩

variable {site : Int} {test : Row → Nat → Prop} {t : Nat}

theorem necessary (h : Causal site test) (g : Sound test) (n : Nat)
    (a : test ((code repeatOne).row (zeros n)) t) :
    deadline (wire repeatOne site) n ≤ t := by
  by_cases z : deadline (wire repeatOne site) n≤t
  · exact z
  apply False.elim
  apply forever n
  apply g _ t
  apply h _ _ _ _ a
  intro u v i e
  have q := extended repeatOne (zeros n)
  rw [show (zeros n).length=n by simp [zeros]] at q
  change ¬(site-(panel repeatOne).tap (3*n+2)).toNat≤t at z
  exact ((q.after u).2 i (by omega)).symm

def accepts (site : Int) (x : Row) (t : Nat) :=
  (wire repeatOne site).listen (column x site) none t=true

theorem localTest (a : live repeatOne site) : Causal site (accepts site) := by
  intro x y t e h
  have r := causal (s:=column x site) (t:=column y site) a none t
    (fun k l => e k l site (Int.le_refl _))
  exact r.symm.trans h

theorem exactTest (a : live repeatOne site) (w : Word) :
    Halts next CTS.halted (initial repeatOne w) ↔
      ∃ t, accepts site ((code repeatOne).row w) t := observed a w none

theorem optimal (a : live repeatOne site) (n : Nat) :
    let d := deadline (wire repeatOne site) n
    let x := (code repeatOne).row (zeros n)
    accepts site x d ∧ ∀ t<d, ¬accepts site x t := by
  constructor
  · rw [accepts,heard a]
    exact (trial a (zeros n) none n).mpr ⟨n,Nat.le_refl _,empty n⟩
  intro t u v
  have s : Sound (accepts site) :=
    fun w k g => (exactTest a w).mpr ⟨k,g⟩
  exact Nat.not_le_of_lt u (necessary (localTest a) s n v)

/-- Any always-on spatial or temporal marker at a fixed absolute
site must complete its last sample no earlier than this threshold. -/
theorem marker (m : Cook.Marker) (site : Int)
    (h : ∀ w, (∃ t, m.present ((code repeatOne).row w) t site) →
        Halts next CTS.halted (initial repeatOne w)) (n t : Nat)
    (a : m.present ((code repeatOne).row (zeros n)) t site) :
    deadline (wire repeatOne site) n ≤
      t+(match m.axis with | .space => 0 | .time => m.word.length-1) := by
  let d := match m.axis with | .space => 0 | .time => m.word.length-1
  let r := fun (x : Row) (e : Nat) => ∃ u, e=u+d ∧ m.present x u site
  have c : Causal site r := by
    rintro x y _ g ⟨u,rfl,v⟩
    refine ⟨u,rfl,?_⟩
    intro k
    have p : m.dt k≤d := by
      have := k.isLt
      unfold d Cook.Marker.dt
      cases m.axis <;> simp <;> omega
    exact (g (u+m.dt k) (by omega) (site+↑(m.dx k)) (by omega)).symm.trans (v k)
  have s : Sound r := by
    rintro w e ⟨u,_,g⟩
    exact h w ⟨u,g⟩
  exact necessary c s n ⟨t,rfl,a⟩

end Rule30.ForwardQueue
