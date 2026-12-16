import Rule30.CanalBallotJunctionRaw

/-! Every continuing branch can be tested again after any finite
series of ordinary rounds or matched changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen
open Cycle (solo pair)
set_option Elab.async false

def resume (y : Nat → Row) (b : Int) (l : List Bool) (f g : Bool) (i : Nat) :=
  if i<549 then y i else Repair.series f g l (y 549) (b-205) (i-549)

def Empty (y : Nat → Row) (b : Int) (k : Nat) := read y b k=[]

variable {x : Row} {b : Int} {p q e u v f g : Bool} {k n : Nat} {l : List Bool}
  {y : Nat → Row}

theorem inside (y : Nat → Row) (b : Int) (l : List Bool) (f g : Bool) (i : Nat) :
    resume y b l f g (549+i)=Repair.series f g l (y 549) (b-205) i := by
  rw [resume,if_neg (by omega),Nat.add_sub_cancel_left]

theorem unchanged (x : Row) (b : Int) (n : Nat) :
    resume (run x) b (List.replicate n false) false false=run x := by
  funext t
  rw [resume,Repair.ordinary,←run_add]
  split
  · rfl
  rw [show 549+(t-549)=t by omega]

theorem intervention (x : Row) (b : Int) (n : Nat) (f : Bool) :
    resume (run x) b (List.replicate n false) f (!f)=
      Repair.intervene x (549+258*n+Repair.lag f) (b-205-82*↑n+Repair.port f) := by
  funext t
  rw [resume,Repair.single,Repair.prepend,Nat.add_assoc]

theorem past (h : Repair.Ready (y 549) (b-205)) (n : Nat) (a : n≤l.length ∨ f=g) :
    Repair.Show (resume y b l f g) (b-41-82*↑(n+2:Nat)) (33+258*(n+2))
      (if n≤l.length then l[n]?.getD f else false)
      (if n≤l.length then l[n]?.getD g else false) := by
  unfold Repair.Show
  rw [show b-41-82*↑(n+2:Nat)=b-205-82*↑n by omega,show 33+258*(n+2)=549+258*n by omega,
    Nat.add_assoc,Nat.add_assoc,inside,inside,inside]
  by_cases z : n≤l.length
  · rw [if_pos z,if_pos z]
    exact h.tapes _ _ z
  rw [if_neg z,if_neg z,a.resolve_left z]
  exact h.follow _ (by omega)

theorem Seed.initialLive (h : Seed x b p q) (a : allowed e u v=true) (r : result p q e u v=true)
    (i : k<15) : ¬Empty (path x (b-41) e u v) b k := by
  have z : Two.positive (choice p q ((e ^^ u) ^^ v))=false := by
    rw [(finalForm p q e u v).2.2,r];rfl
  unfold Empty
  rw [h.display a _ (.inr z)]
  by_cases g : k<11
  · exact Cycle.early _ _ g
  rw [select,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact Cycle.endless z k

theorem noEmpty (h : Repair.Ready (y 549) (b-205)) (w : ∀k<15,¬Empty y b k)
    (a : k<17+3*l.length ∨ f=g) : ¬Empty (resume y b l f g) b k := by
  unfold Empty
  by_cases j : k<15
  · have z : date k<549 := by
      unfold date Repair.delay
      repeat' first | omega | split
    rw [read,resume,if_pos z]
    exact w k j
  let n := (k-15)/3
  have guard : n≤l.length ∨ f=g := by
    rcases a with r|r
    · left;unfold n;omega
    exact .inr r
  obtain ⟨c,d,e⟩ := readings b _ _ (past h n guard)
  rcases show k=9+3*(n+2) ∨ k=10+3*(n+2) ∨ k=11+3*(n+2) by unfold n;omega with t|t|t
  · rw [t,c];simp [solo,pair];split <;> simp
  · rw [t,d];simp
  rw [t,e]
  by_cases s : f=g
  · rw [s,if_pos rfl];decide
  have z := a.resolve_right s
  have m : n<l.length := by omega
  rw [List.getElem?_eq_getElem m,if_pos (by simp)]
  decide

theorem Seed.stop (h : Seed x b p q) (a : allowed e u v=true) (r : result p q e u v=true)
    (l : List Bool) (f : Bool) :
    FirstAt (Empty (resume (path x (b-41) e u v) b l f (!f)) b) (17+3*l.length) := by
  have z := h.repair a r
  have k := (readings b _ _ (past (l:=l) (f:=f) (g:=!f) z l.length (.inl (by omega)))).2.2
  refine ⟨?_,fun i g => noEmpty z (fun _ t => h.initialLive a r t) (.inl g)⟩
  unfold Empty
  rw [show 17+3*l.length=11+3*(l.length+2) by omega,k,List.getElem?_eq_none (by omega)]
  cases f <;> simp

theorem Seed.ongoing (h : Seed x b p q) (a : allowed e u v=true) (r : result p q e u v=true)
    (l : List Bool) (f : Bool) (k : Nat) :
    ¬Empty (resume (path x (b-41) e u v) b l f f) b k :=
  noEmpty (h.repair a r) (fun _ t => h.initialLive a r t) (.inr rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
