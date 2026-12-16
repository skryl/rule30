import Rule30.CopperGuardMeetRank

/-! A head that toggles every T moving ticks, with T even, protects
the next rank position against a change of the adjacent seed bit.
This is an identity for raw Rule 30, independent of parsing. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardMeet (transfer)

variable {x y : Row} {d : Int} {T : Nat}

private theorem tick (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=(frame x t i ^^ (frame x t (i+1) || frame x t (i+2))) := by
  rw [Ruler.add,frame,run,run,step,Int.natCast_one,Int.add_sub_cancel,
    show i+1+1=i+2 by omega]
  rfl

private def delta (x y : Row) (d : Int) (t : Nat) :=
  frame y t (d-2) ^^ frame x t (d-2)

private theorem change (h : Rightmost y x (d-1)) (t : Nat) :
    delta x y d (t+1)=(delta x y d t ^^ !(frame x t d)) := by
  have z := Ruler.front h t
  rw [delta,delta,tick,tick,show d-2+1=d-1 by omega,show d-2+2=d by omega,
    Bool.eq_not_of_ne z.1,z.2 d (by omega)]
  exact (by decide : ∀a b u v : Bool,
    ((a ^^ ((!u) || v)) ^^ (b ^^ (u || v)))=((a ^^ b) ^^ !v)) _ _ _ _

private theorem shift (a : Rightmost (frame x T) x d) (t : Nat) :
    frame x (T+t) d=(!(frame x t d)) := by
  rw [Ruler.add]
  exact Bool.eq_not_of_ne (Ruler.front a t).1

private theorem alternate (a : Rightmost (frame x T) x d) (h : Rightmost y x (d-1))
    (t : Nat) :
    (delta x y d (T+t) ^^ delta x y d t)=
      ((delta x y d T ^^ delta x y d 0) ^^ decide (t%2=1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : decide ((t+1)%2=1)=(!decide (t%2=1)) := by
      by_cases g : t%2=1
      · simp [g,show (t+1)%2≠1 by omega]
      simp [g,show (t+1)%2=1 by omega]
    rw [←Nat.add_assoc,change h (T+t),change h t,shift a,Bool.not_not,e]
    exact (by decide : ∀i j k q v : Bool, (i ^^ j)=(k ^^ q) →
      ((i ^^ v) ^^ (j ^^ !v))=(k ^^ !q)) _ _ _ _ _ ih

theorem nextBelow (a : Rightmost (frame x T) x d) (h : Rightmost y x (d-1))
    (e : T%2=0) (b : Rightmost (frame x (T+T)) x (d-2)) :
    Rightmost (frame y (T+T)) y (d-2) := by
  have s := alternate a h T
  rw [e,decide_eq_false (by decide : (0:Nat)≠1),Bool.xor_false] at s
  have f : delta x y d (T+T)=delta x y d 0 :=
    (by decide : ∀u v w : Bool,(u ^^ v)=(v ^^ w) → u=w) _ _ _ s
  rw [delta,delta,Ruler.origin,Ruler.origin] at f
  constructor
  · exact (by decide : ∀i j k l : Bool,(i ^^ j)=(k ^^ l) → j≠l → i≠k) _ _ _ _ f b.1
  intro i u
  have g := Ruler.front h (T+T)
  by_cases l : i=d-1
  · subst i
    rw [Bool.eq_not_of_ne g.1,b.2 _ (by omega),Bool.eq_not_of_ne h.1]
  rw [g.2 _ (by omega),b.2 _ u,h.2 _ (by omega)]


theorem exactParity (a : Rightmost (frame x T) x d) (h : Rightmost y x (d-1))
    (b : Rightmost (frame x (T+T)) x (d-2)) :
    Rightmost (frame y (T+T)) y (d-2) ↔ T%2=0 := by
  refine ⟨fun g => ?_,fun e => nextBelow a h e b⟩
  have s := alternate a h T
  by_cases v : T%2=0
  · exact v
  rw [decide_eq_true (by omega : T%2=1),delta,delta,delta,Ruler.origin,Ruler.origin] at s
  exact False.elim ((by decide : ∀ i j k l m n : Bool, i≠k → j≠l →
    (i ^^ j ^^ (m ^^ n))≠(m ^^ n ^^ (k ^^ l) ^^ true)) _ _ _ _ _ _ g.1 b.1 s)

private def seed (v : Bool) : Row := fun i => decide (i=3) || (decide (i=1) && v)

private theorem emptyRight (v : Bool) (t : Nat) (i : Int) (l : i>3) :
    frame (seed v) t i=false := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,seed,decide_eq_false (by omega),decide_eq_false (by omega)];rfl
  | succ t ih => rw [tick,ih i l,ih _ (by omega),ih _ (by omega)];rfl

theorem oddExample :
    ∃ x y : Row, (∀i>(2:Int), y i=x i) ∧
    Rightmost (frame x 1) x 2 ∧ Rightmost (frame y 1) y 2 ∧
    Rightmost (frame x 2) x 0 ∧ ¬Rightmost (frame y 2) y 0 := by
  have a : Rightmost (frame (seed false) 1) (seed false) 2 := by
    refine ⟨by decide,fun i l => ?_⟩
    by_cases q : i=3
    · subst i;decide
    rw [emptyRight _ _ _ (by omega),seed,decide_eq_false (by omega)];simp
  have b : Rightmost (frame (seed false) 2) (seed false) 0 := by
    refine ⟨by decide,fun i l => ?_⟩
    rcases show i=1 ∨ i=2 ∨ i=3 ∨ 3<i by omega with rfl|rfl|rfl|v
    · decide
    · decide
    · decide
    rw [emptyRight _ _ _ v,seed,decide_eq_false (by omega)];simp
  have h : Rightmost (seed true) (seed false) (2-1) := by
    refine ⟨by decide,fun i l => ?_⟩
    rw [seed,seed,decide_eq_false (by omega : i≠1)]
    simp
  have f : ∀i>(2:Int),seed true i=seed false i := fun i l => h.2 i (by omega)
  exact ⟨_,_,f,a,transfer a f,b,fun q => (by decide : 1%2≠0) ((exactParity a h b).mp q)⟩

end Rule30.Coupler.Rank
