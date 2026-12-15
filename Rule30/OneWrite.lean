import Rule30.OneRun

/-! Scale and return use the same counter. The subsequent first lower
one comparison takes over that counter at exactly the new opening. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body)
open Plan (Target)
open Pulse (Word)
open ForwardTandem (opening)
variable {p : Target}

def reading (a : Code p) (s : Nat) := State.mk (seek a) (gap p.prog s)

theorem catchUp (a : Code p) (n i d : Nat) (w : Word) (h : 0<i)
    (l : i≤now p n w) (e : 32*d≤3*n) :
    Route i ⟨.wait a,due (now p n w) i d⟩ (now p n w+1)
      (reading a (opening n w)) := by
  induction k : now p n w-i generalizing i with
  | zero =>
    obtain rfl : i=now p n w := by omega
    have r := Route.one (now p n w) ⟨.wait a,due (now p n w) (now p n w) d⟩
    rw [scan_wait,if_pos ((pulse p n _ d w h l e).mpr rfl)] at r
    simpa only [now,strobe,reading] using r
  | succ k ih =>
    have r := Route.one i ⟨.wait a,due (now p n w) i d⟩
    rw [scan_wait,if_neg (fun b => absurd ((pulse p n _ d w h l e).mp b) (by omega))] at r
    rw [show due (now p n w) i d-32=due (now p n w) (i+1) d by unfold due;omega] at r
    exact r.trans (ih (i+1) (by omega) (by omega) (by omega))

theorem reachPower (a : Code p) (n : Nat) (u : Word) (h : 0<body a.prod)
    (i : Nat) (l : i≤spare p n u) :
    Route (now p n u+1) ⟨.grow a,guess p (body a.prod) (size n u) 0⟩
      (now p n u+1+i) ⟨.grow a,guess p (body a.prod) (size n u) i⟩ := by
  induction i with
  | zero => exact Route.refl ..
  | succ i ih =>
    have r := Route.one (now p n u+1+i) ⟨.grow a,guess p (body a.prod) (size n u) i⟩
    rw [advance,by_clock,←cost,if_neg (rejected p _ n i u h l),larger] at r
    exact (ih (by omega)).trans r

theorem write (a : Code p) (n : Nat) (u : Word) (h : 0<body a.prod)
    (r : a.r=slot p (size n u)) (l : size n u≤(p.width+2)*n) :
    Route (now p n u+1) (launched (.grow a) (gap p.prog (opening n u)))
      (now p n (u++a.prod)+1) (reading (a.step a.prod) (opening n (u++a.prod))) := by
  let j := spare p n u
  have k := reachPower a n u h j (Nat.le_refl _)
  rw [first,←r] at k
  have z := Route.one (now p n u+1+j) ⟨.grow a,guess p (body a.prod) (size n u) j⟩
  rw [advance,by_clock,←cost,if_pos (accepted p _ n u h),release p n u a.prod h] at z
  apply (k.trans z).trans
  exact catchUp _ _ _ _ _ (by omega) (fits p n u _ h)
    (Nat.le_trans (error_bound p _ _ l) (by omega))

end Rule30.One
