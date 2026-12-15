import Rule30.OneWrite

/-! Only increases of the actual zero run trigger a choice. The
seven-state residue clock counts strobes since the last increase. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (panel)
open Caliper (ray high)
open ForwardTandem (Aligned blank clear)
open Plan (Target)

def date (p : Target) (s : Nat) := unit p.prog*s+1

theorem strict (p : CTS.Program) (s t : Nat) (a : 0<s) (b : 0<t) :
    blank ((panel p).stream t) (ray p s)=true ↔ gap p s<gap p t := by
  obtain ⟨h,_,_⟩ := high p a
  obtain ⟨g,v,u⟩ := high p b
  unfold gap
  rw [clear]
  constructor
  · intro e
    by_cases f : ray p s≤ray p t
    · rw [e _ f g] at v;contradiction
    omega
  intro z i lo hi
  exact u i (by omega) hi

variable {p : Target}

theorem passage (a : Code p) (b : Bool) (i : Fin 7) (s d : Nat) :
    let x : State p := ⟨.read a b i,d⟩
    Route (date p s) x (date p (s+1))
      (applyOne true (gap p.prog (s+1)) (4*(unit p.prog*(s+1))) x) := by
  let x : State p := ⟨.read a b i,d⟩
  have h : ∀ j, j<unit p.prog → walk (date p s) x j=x := by
    intro j l
    induction j with
    | zero => rfl
    | succ j ih =>
      have e : (date p s+j)%unit p.prog≠0 := by
        rw [date,Nat.add_assoc,Nat.mul_add_mod_self_left,Nat.add_comm 1 j,Nat.mod_eq_of_lt l]
        omega
      rw [walk,ih (by omega)]
      simp [x,advance,applyOne,active,e]
  have z := min_unit p.prog
  have r : Route (date p s) x (unit p.prog*(s+1)) x :=
    ⟨unit p.prog-1,by rw [date,Nat.mul_succ];omega,h _ (by omega)⟩
  have y := Route.one (unit p.prog*(s+1)) x
  rw [advance,strobe,show active p (unit p.prog*(s+1))=true by
      simp [active,Nat.mul_mod_right]] at y
  exact r.trans y

theorem smaller (a : Code p) (b : Bool) (s k : Nat)
    (h : ∀ j, 0<j → j≤k → gap p.prog (s+j)≤gap p.prog s) :
    Route (date p s) ⟨.read a b 0,gap p.prog s⟩ (date p (s+k))
      ⟨.read a b (phase k),gap p.prog s⟩ := by
  induction k with
  | zero => exact Route.refl ..
  | succ k ih =>
    have m := passage a b (phase k) (s+k) (gap p.prog s)
    dsimp only at m
    rw [Nat.add_assoc s k 1,miss _ _ _ _ _ _ (Nat.not_lt.mpr (h _ (by omega) (Nat.le_refl _))),
      inc_phase] at m
    exact (ih fun j g l => h _ g (by omega)).trans m

def beginRead (a : Code p) (b : Bool) (s : Nat) : State p :=
  ⟨.read a b 0,gap p.prog s⟩

theorem strike (a : Code p) (b : Bool) (s k : Nat) (l : 0<k)
    (v : gap p.prog s<gap p.prog (s+k))
    (h : ∀ j, 0<j → j<k → gap p.prog (s+j)≤gap p.prog s) :
    Route (date p s) (beginRead a b s) (date p (s+k))
      (launched (record a b (phase k)) (gap p.prog (s+k))) := by
  cases k with
  | zero => omega
  | succ k =>
    have m := passage a b (phase k) (s+k) (gap p.prog s)
    dsimp only at m
    rw [Nat.add_assoc s k 1,rise _ _ _ _ _ _ v,inc_phase] at m
    exact (smaller a b s k (fun _ g f => h _ g (by omega))).trans m

theorem hop (a : Code p) (b : Bool) {s k m : Nat} (e : s=2^k*(2*m+1)) :
    Route (date p s) (beginRead a b s) (date p (s+2^k))
      (launched (record a b (phase (2^k))) (gap p.prog (s+2^k))) := by
  have h : 0<s := by rw [e];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have f : Aligned p.prog (panel p.prog).stream ⟨s,ray p.prog s⟩ s :=
    ⟨h,fun _ => rfl,high p.prog h⟩
  apply strike a b s (2^k) (Nat.two_pow_pos k)
  · exact (strict p.prog s (s+2^k) h (Nat.add_pos_left h _)).mp (f.new e)
  intro u g l
  exact Nat.le_of_not_gt fun v => by
    have q := (strict p.prog s (s+u) h (by omega)).mpr v
    have r : blank ((panel p.prog).stream (s+u)) (ray p.prog s)=false := f.before e u g l
    rw [r] at q
    contradiction

end Rule30.One
