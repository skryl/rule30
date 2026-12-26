import Rule30.SuccinctWestCubeRun

/-! The first non-idle instruction is found at one of two dates.
Its computed bit flip also reaches the same site five, even in the
presence of an arbitrary finite suffix of later instructions. No
claim about the execution of that suffix follows. -/
namespace Rule30.Succinct.West.Wave.Cube.Four
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local irreducible] Rule30.run

structure Op where
  u : Bool
  v : Bool
  e : Bool
  q : Bool

def Op.control (p : Op) := p.u && p.v && p.e
def Op.full (p : Op) := p.control && p.q
def Op.target (p : Op) := p.q ^^ p.control

def lay (k : Nat) : List Op → Row
  | [] => stock
  | p::w => put (8*k) p.u p.v p.e p.q (lay (k+1) w)

theorem future (k : Nat) (w : List Op) (i : Int) (l : left (8*k)+16≤i) :
    lay k w i=stock i := by
  induction w generalizing k with
  | nil => rfl
  | cons p w ih =>
    rw [lay,put,if_neg (by omega)]
    exact ih (k+1) (by unfold left date at *;omega)

theorem past (k : Nat) (w : List Op) (i : Int)
    (l : i<left (8*(k+w.length))+137216-10) : lay k w i=stock i := by
  induction w generalizing k with
  | nil => rfl
  | cons p w ih =>
    rw [List.length_cons] at l
    have a : i<left (8*k)-10 := by unfold left date at *;omega
    rw [lay,put,if_neg (by omega)]
    exact ih (k+1) (by rw [show k+1+w.length=k+(w.length+1) by omega];exact l)

theorem ready (k : Nat) (p : Op) (w : List Op) :
    Ready (lay k (p::w)) (8*k) p.u p.v p.e p.q :=
  set (8*k) p.u p.v p.e p.q
    (fun i l => future (k+1) w i (by unfold left date at *;omega))

theorem skip (k : Nat) (w : List Op) (p : Op) (h : p.full=true) :
    lay k (p::w)=lay (k+1) w := by
  have a : p=⟨true,true,true,true⟩ := by
    rcases p with ⟨u,v,e,q⟩
    simp only [Op.full,Op.control,Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    rfl
  subst p
  funext i
  by_cases b : i<left (8*k)-10
  · rw [lay,put,if_neg (by omega)]
  have l := future (k+1) w i (by unfold left date at *;omega)
  rw [lay,put,l]
  exact congrFun (idle (8*k)) i

theorem skipAll (k : Nat) (a b : List Op) (e : ∀p∈a,p.full=true) :
    lay k (a++b)=lay (k+a.length) b := by
  induction a generalizing k with
  | nil => rfl
  | cons p a ih =>
    rw [List.cons_append,skip _ _ _ (e p List.mem_cons_self),
      ih (k+1) (fun r h => e r (List.mem_cons_of_mem _ h)),List.length_cons,
      show k+1+a.length=k+(a.length+1) by omega]

theorem locate (k : Nat) (a b : List Op) (p : Op)
    (e : ∀r∈a,r.full=true) (f : p.full=false) :
    let x := lay k (a++p::b)
    let n := 8*(k+a.length)
    First x (arrival n p.u p.v p.e) ∧
    run x (date n) 0=p.control ∧ run x (date n+12) 5=p.target := by
  rw [skipAll k _ _ e]
  have h := ready (k+a.length) p b
  exact ⟨first h f,(receive (triple h)).1,flip h⟩

theorem scan (k : Nat) (w : List Op) :
    alarm.eventually (lay k w) ↔ ∃p∈w,p.full=false := by
  induction w generalizing k with
  | nil =>
    simp only [lay,Detector.eventually,List.not_mem_nil,false_and,exists_false,iff_false]
    exact fun ⟨t,f⟩ => Dock.dark 77 t f
  | cons p w ih =>
    cases h : p.full with
    | false =>
      exact iff_of_true ⟨_,(first (ready k p w) h).2⟩ ⟨p,List.mem_cons_self,h⟩
    | true =>
      rw [skip _ _ _ h,ih]
      simp [h]

end Rule30.Succinct.West.Wave.Cube.Four
