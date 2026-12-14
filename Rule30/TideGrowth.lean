import Rule30.TideRoute
import Rule30.Ruler
import Rule30.WatchHeadBoundary

/-!
On each fixed right-going ray a blank right exterior forces a dyadic
period. In contrast, the moving substrate on any ray has a factor of
seven in its period. A bounded width can recur at most once in each
of finitely many residue classes. Thus the width tends to infinity,
despite its repeated losses.
-/
namespace Rule30.Tide
open Ruler (frame)
open HeadBoundary (power)

private theorem modPeriod {α : Type} {f : Nat → α} {n : Nat}
    (p : ∀ t, f (t+n)=f t) (t : Nat) : f t=f (t%n) := by
  have g (k : Nat) : f (t%n+n*k)=f (t%n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,p,ih]
  have := g (t/n)
  rwa [Nat.mod_add_div] at this

def material (i : Int) (t : Nat) : Bool := substrate t (i+↑t)

theorem material_eq (i : Int) {t v : Nat} (h : t%42=v%42) :
    material i t=material i v := by
  unfold material substrate phase
  congr 1
  omega

private theorem oddShift (n : Nat) :
    9*(2*2^n)%42=18 ∨ 9*(2*2^n)%42=36 ∨ 9*(2*2^n)%42=30 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
    omega

private theorem differs (u : Fin 42) (v : Fin 42)
    (d : v.val=18 ∨ v.val=36 ∨ v.val=30) :
    ∃ k : Fin 14, ink (u.val+9*k.val) ≠ ink (u.val+9*k.val+v.val) := by
  apply Classical.byContradiction
  intro bad
  have all (k : Fin 14) : ink (u.val+9*k.val) = ink (u.val+9*k.val+v.val) :=
    Classical.byContradiction (fun ne => bad ⟨k,ne⟩)
  clear bad
  revert u v
  decide +kernel

theorem excludes (i : Int) (t n : Nat) :
    ∃ k : Nat, k<14 ∧ material i (t+k)≠material i (t+k+power n) := by
  obtain ⟨k,f⟩ := differs ⟨_,small t (i+↑t)⟩
    ⟨9*power n%42,Nat.mod_lt _ (by decide)⟩ (oddShift (n-3))
  dsimp only at f
  refine ⟨k.val,k.isLt,?_⟩
  unfold material substrate
  rw [show phase (t+k.val) (i+↑(t+k.val:Nat))=
        (phase t (i+↑t)+9*k.val)%42 by unfold phase; omega,
      show phase (t+k.val+power n) (i+↑(t+k.val+power n:Nat))=
        (phase t (i+↑t)+9*k.val+9*power n%42)%42 by unfold phase; omega,
      reduced,reduced]
  exact f

namespace Board

variable (s : Board)

theorem dyadic (i : Int) (n : Nat) (b : s.right<i+↑n) (t : Nat) :
    frame s.x (t+power n) i=frame s.x t i :=
  HeadBoundary.returns n (j:=i) (fun u h => s.blank u (by omega)) t i (by omega)

theorem escapes (i : Int) (t : Nat) :
    ∃ u, t≤u ∧ frame s.x u i≠material i u := by
  let n := (s.right-i+1).toNat
  obtain ⟨k,_,d⟩ := excludes i t n
  have p := s.dyadic i n (by unfold n; omega) (t+k)
  by_cases h : frame s.x (t+k) i=material i (t+k)
  · exact ⟨t+k+power n,by omega,by rw [p,h];exact d⟩
  exact ⟨t+k,by omega,h⟩

theorem apart {t u : Nat} (p : t<u) (e : t%42=u%42) :
    frame s.x t ≠ frame s.x u := by
  intro h
  let i := s.left-2*↑u
  let d := u-t
  have a : 0<d := by unfold d; omega
  have r (k : Nat) : frame s.x (t+(k+d)) i = frame s.x (t+k) i := by
    rw [show t+(k+d)=u+k by unfold d; omega,Ruler.add s.x u k,
      Ruler.add s.x t k,h]
  have q (k : Nat) : material i (t+(k+d))=material i (t+k) := by
    apply material_eq
    unfold d
    omega
  obtain ⟨v,m,g⟩ := s.escapes i t
  have c := modPeriod (f:=fun k => frame s.x (t+k) i) r (v-t)
  have b := modPeriod (f:=fun k => material i (t+k)) q (v-t)
  have l := Nat.mod_lt (v-t) a
  rw [Nat.add_sub_of_le m] at c b
  apply g
  rw [c,b]
  apply s.leftSide
  unfold i d at *
  omega

def classes (n : Nat) := 42*power n

theorem few (n : Nat) {t u : Nat} (p : t<u)
    (b : s.width t≤↑n) (c : s.width u≤↑n) :
    t%classes n ≠ u%classes n := by
  intro e
  have q : t%42=u%42 := by
    have a : 42 ∣ classes n := Nat.dvd_mul_right ..
    rw [← Nat.mod_mod_of_dvd t a,← Nat.mod_mod_of_dvd u a,e]
  have r : t%power n=u%power n := by
    have a : power n ∣ classes n := Nat.dvd_mul_left ..
    rw [← Nat.mod_mod_of_dvd t a,← Nat.mod_mod_of_dvd u a,e]
  apply s.apart p q
  funext i
  by_cases k : s.right<i+↑n
  · have g := modPeriod (f:=fun w => frame s.x w i) (s.dyadic i n k)
    dsimp only at g
    rw [g t,g u,r]
  unfold width at b c
  change run s.x t (i+↑t)=run s.x u (i+↑u)
  rw [(s.cut t).before _ (by omega),(s.cut u).before _ (by omega)]
  exact material_eq i q

theorem diverges (n : Nat) : ∃ T, ∀ t≥T, ↑n<s.width t := by
  have h (m : Nat) : ∃ T, ∀ t≥T, s.width t≤↑n → m≤t%classes n := by
    induction m with
    | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨T,r⟩ := ih
      by_cases occ : ∃ u, T≤u ∧ s.width u≤↑n ∧ u%classes n=m
      · obtain ⟨u,p,a,b⟩ := occ
        refine ⟨u+1,?_⟩
        intro t l w
        have := r t (by omega) w
        have := s.few n (t:=u) (u:=t) (by omega) a w
        omega
      refine ⟨T,?_⟩
      intro t l w
      have := r t l w
      have g : t%classes n ≠ m := fun v => occ ⟨t,l,w,v⟩
      omega
  obtain ⟨T,g⟩ := h (classes n)
  refine ⟨T,?_⟩
  intro t ht
  have d := Nat.mod_lt t (show 0<classes n from
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  have := g t ht
  omega

end Board
end Rule30.Tide
