import Rule30.CompassBellCrestSplitActive
import Rule30.CompassRingColorUpper

/-!
A finite scan of the raw binary tape cannot produce the result.
We count transformations as well as states since the mirrored
second half repeats each operand in a different position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)
open Ring.Peak
open Ring.Peak.Color (Count)

theorem repeatEnd (u : Word) (m : Nat) : copies u (m+1)=copies u m++u := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,copies,List.append_assoc];exact congrArg (u++·) ih

theorem wrap (u : Word) (m : Nat) (b : Bool) :
    pair (List.replicate m b++u)=copies (symbol b) m++pair u++copies (symbol (!b)) m := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,pair,ih,repeatEnd (symbol (!b)),copies]
    simp only [List.append_assoc]

theorem unroll (m n : Nat) :
    pair (Rise.pair m n)=copies U m++(copies D n++copies U n)++copies D m := by
  rw [Rise.pair,wrap,←List.append_nil (List.replicate n false),wrap]
  simp only [symbol,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,pair,
    List.append_nil]

private theorem tables {S : Type} (c : Count S) (k : Nat) :
    Nonempty (Count (Fin k → S)) := by
  induction k with
  | zero => exact ⟨⟨1,fun _ => 0,fun _ => Nat.zero_lt_one,
      fun f g _ => funext (fun i => Fin.elim0 i)⟩⟩
  | succ k ih =>
    obtain ⟨d⟩ := ih
    let key := fun f : Fin (k+1) → S => (f 0,fun i : Fin k => f i.succ)
    let p := c.pair d
    refine ⟨⟨p.size,fun f => p.index (key f),fun f => p.below _,?_⟩⟩
    intro f g e
    have v := p.distinct _ _ e
    funext i
    exact Fin.cases (congrArg Prod.fst v) (fun j => congrFun (congrArg Prod.snd v) j) i

private theorem functions {S : Type} (c : Count S) (s : S) : Nonempty (Count (S → S)) := by
  classical
  obtain ⟨d⟩ := tables c c.size
  let inv (i : Fin c.size) := if h : ∃ a,c.index a=i.val then Classical.choose h else s
  have spec (a : S) : inv ⟨_,c.below a⟩=a := by
    let p : ∃ b,c.index b=c.index a := ⟨_,rfl⟩
    unfold inv;rw [dif_pos p]
    exact c.distinct _ _ (Classical.choose_spec p)
  refine ⟨⟨d.size,fun f => d.index (f ∘ inv),fun f => d.below _,?_⟩⟩
  intro f g e
  funext a
  have v := congrFun (d.distinct _ _ e) ⟨_,c.below a⟩
  simpa only [Function.comp_apply,spec] using v

def accepts (w : Word) := Halts CTS.next target.marked (initial w)

theorem nonregular {L : Word → Prop} (labels : ∀ a : Input,L a.seed ↔ accepts a.seed) :
    ¬Color.regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  obtain ⟨f⟩ := functions count init
  let c := f.pair f
  let h := c.size
  let move (w : Word) (s : S) := w.foldl step s
  let effects (m : Nat) := (move (copies U m),move (copies D m))
  have distinguish (m n : Nat) (x : m<h+1) (y : n<h+1) (l : m<n)
      (e : effects m=effects n) : False := by
    have b : h<2^h := Nat.lt_two_pow_self
    let a : Input := ⟨h,m,n,by omega,by omega⟩
    let d : Input := ⟨h,n,n,by omega,by omega⟩
    have read (u : Input) :
        flag (u.seed.foldl step init)=true ↔ u.hit := ((ok _).trans (labels u)).trans u.verdict
    have agree : a.seed.foldl step init=d.seed.foldl step init := by
      have u : move (copies U m)=move (copies U n) := congrArg Prod.fst e
      have v : move (copies D m)=move (copies D n) := congrArg Prod.snd e
      unfold move at u v
      simp only [Input.seed,Input.data,tape,unroll,a,d,List.foldl_append]
      rw [congrFun u,congrFun v]
    have g := (read a).mpr l
    rw [agree] at g
    exact Nat.lt_irrefl _ ((read d).mp g)
  suffices h+1≤h by omega
  apply Triad.numbers (fun i => c.index (effects i)) _ _ (fun _ _ => c.below _)
  intro i j x y e
  have r := c.distinct _ _ e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (distinguish _ _ x y l r)
  · exact l
  exact False.elim (distinguish _ _ y x l r.symm)

theorem sourceNonregular : ¬Color.regular accepts := nonregular (fun _ => Iff.rfl)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
