import Rule30.HiddenTileTwigTurn

/-! One turn consumes exactly 39485 sites in right-moving
coordinates. Its initial prefix is fixed before a continuation
is selected. -/
namespace Rule30.HiddenTile.Twig
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (State)
open Willow (static)
open Fir (view)
open Routing.Op (ready recover)

variable {x y : Row} {j i : Int}

theorem opSame {o : Routing.Op} (s : o.Safe) (l : i<0)
    (h : ∀k,i+↑o.width≤k → k<0 → x k=y k) :
    o.load x i=o.load y i := by
  obtain ⟨a,b⟩ := ready s x
  obtain ⟨c,d⟩ := ready s y
  apply recover (n:=(-i-↑o.width).toNat) s a c _ i (by omega) l
  intro k p q
  rw [b _ q,d _ q]
  by_cases f : i+↑o.width≤0
  · exact h _ (by omega) q
  omega

theorem denseSame (qs : List Nat) (a : qs.all Dense.safe=true) (l : i<0)
    (h : ∀k,i+19*↑qs.length≤k → k<0 → x k=y k) :
    Dense.load qs x i=Dense.load qs y i := by
  induction qs generalizing i with
  | nil =>
    rw [Dense.load,Dense.load]
    exact h _ (by simp) l
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    rw [Dense.load,Dense.load]
    apply opSame (Dense.shielded a.1) l
    intro k p u
    change i+↑(19:Nat)≤k at p
    apply ih a.2 u
    intro r b c
    rw [List.length_cons] at h
    exact h _ (by omega) c

theorem mapsSame (ks : Five.Maps.Program) (l : i<0)
    (h : ∀k,i+38*↑ks.length≤k → k<0 → x k=y k) :
    Five.Maps.load ks x i=Five.Maps.load ks y i := by
  induction ks generalizing i with
  | nil =>
    rw [Five.Maps.load,Five.Maps.load]
    exact h _ (by simp) l
  | cons q ks ih =>
    rw [Five.Maps.load,Five.Maps.load]
    apply denseSame _ (Five.Maps.safe q) l
    intro k p u
    change i+19*↑(2:Nat)≤k at p
    apply ih u
    intro r b c
    rw [List.length_cons] at h
    exact h _ (by omega) c

theorem staticSame (f : State → State) (l : i<0) (h : ∀k,i+190≤k → k<0 → x k=y k) :
    static f x i=static f y i := by
  apply mapsSame _ l
  rw [Five.Maps.width]
  exact h

theorem warmSame (n : Nat) (p : i<j) (h : ∀ k,i+↑n≤k → k<j-↑n → x k=y k) :
    warm j n x i=warm j n y i := by
  induction n generalizing x y with
  | zero =>
    rw [warm,warm]
    exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [warm,warm]
    apply ih
    intro k q v
    exact Pine.Stream.putSame (fun a l u => h a (by omega) (by omega))

theorem coreSame (l : i<0) (h : ∀k,i+39105≤k → k<0 → x k=y k) :
    core x i=core y i := by
  rw [core,core]
  apply opSame entry.safe l
  intro a p q
  change i+↑(19:Nat)≤a at p
  apply warmSame _ q
  intro b v s
  apply Cedar.pushSame _ (by omega)
  intro c w z
  rw [view,view,source,source]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro d m n
    rw [target,target,view,view]
    apply denseSame _ commands.safe (by omega)
    intro k u r
    change (-9:Int)+d+19*↑(2:Nat)≤k at u
    exact h _ (by omega) r
  rfl

theorem makeSame (m : Map) (l : i<0) (h : ∀k,i+39485≤k → k<0 → x k=y k) :
    make m x i=make m y i := by
  apply staticSame _ l
  intro a p q
  apply coreSame q
  intro b u v
  apply staticSame _ v
  exact fun k s t => h _ (by omega) t

end Rule30.HiddenTile.Twig
