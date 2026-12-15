import Rule30.CompassBellCrestDialArchive

/-!
Use the fresh register bit to stop at the original row. Every
successful inverse step proves all the recovered bits. The
alternating suffix ensures success on large enough windows.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Scope (Match back backSound backComplete older viewed view)
open Plan.Target (window)

def seek (x : Row) (R : Nat) : Nat → Option (Word × Nat)
  | 0 => none
  | fuel+1 =>
    if R<2 then none else
    if x 2 then (retrieve x R).map (fun w => (w,0)) else
    match back x R 400 with
    | none => none
    | some y => (seek y (R-2000) fuel).map older

def recover (v : Word) :=
  let R := v.length/2
  let a := v.toArray
  seek (fun j => a[(j+↑R).toNat]?.getD false) R (R/2000+1)

def radius (w : Word) (d : Nat) := stop w.length+2000*d

variable {x : Row} {u : Stream} {w : Word} {d R fuel : Nat}

theorem another (u : Stream) (w : Word) (d : Nat) :
    scene u w (d+1)=run (scene u w d) 400 := by
  rw [scene,scene,Nat.mul_succ,run_add]

theorem seekSound (v : u≠[]) (h : Live u d) (m : Match x (scene u w d) R) (n : Nat) :
    seek x R n=some (w,d) ∨ seek x R n=none := by
  induction d generalizing x R n with
  | zero =>
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      rw [seek]
      by_cases l : R<2
      · rw [if_pos l];exact .inr rfl
      rw [if_neg l,m _ (by omega) (by omega),age v h w,if_pos (by simp)]
      change Match x (board u w) R at m
      rw [retrieved m]
      split
      · exact .inl rfl
      exact .inr rfl
  | succ d ih =>
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      rw [seek]
      by_cases l : R<2
      · rw [if_pos l];exact .inr rfl
      rw [if_neg l,m _ (by omega) (by omega),age v h w,if_neg (by simp)]
      cases e : back x R 400 with
      | none => simp [e]
      | some y =>
        rw [another] at m
        have g : Match y (scene u w d) ↑(R-2000:Nat) := backSound (n:=400) (y:=scene u w d) m e
        rcases ih h.prior g n with b|b <;> simp [e,b,older]

theorem seekComplete (v : u≠[]) (h : Live u d) (m : Match x (scene u w d) R)
    (e : radius w d≤R) (l : d<fuel) : seek x R fuel=some (w,d) := by
  unfold radius stop at e
  induction d generalizing x R fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [seek,if_neg (by omega),m _ (by omega) (by omega),age v h w,if_pos (by simp)]
      change Match x (board u w) R at m
      rw [retrieved m,if_pos (by unfold stop;omega)]
      rfl
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [seek,if_neg (by omega),m _ (by omega) (by omega),age v h w,if_neg (by simp)]
      rw [another] at m
      obtain ⟨y,b⟩ := backComplete (n:=400) (y:=scene u w d) m
        ((suffix u w).after (400*d)) (by omega) (by unfold stop;omega)
      have g : Match y (scene u w d) ↑(R-2000:Nat) :=
        backSound (n:=400) (y:=scene u w d) m b
      have a := ih h.prior g (fuel:=n) (by omega) (by omega)
      simp [b,a,older]

theorem decode (x : Row) (R : Nat) :
    recover (window x R)=seek (view x R) R (R/2000+1) := by
  have a : (window x R).length/2=R := by rw [window,List.length_ofFn];omega
  simp only [recover,a,view]

theorem sound (v : u≠[]) (h : Live u d) (R : Nat) :
    recover (window (scene u w d) R)=some (w,d) ∨ recover (window (scene u w d) R)=none := by
  rw [decode]
  exact seekSound v h (viewed _ _) _

theorem complete (v : u≠[]) (h : Live u d) (l : radius w d≤R) :
    recover (window (scene u w d) R)=some (w,d) := by
  rw [decode]
  exact seekComplete v h (viewed _ _) l (by unfold radius at l;omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
