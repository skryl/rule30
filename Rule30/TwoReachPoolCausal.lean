import Rule30.TwoReachPoolMachine

/-!
At any check boundary of the sole matching prefix, changing
one physical zero cell inverts the conjunction seen by the suffix.
At its last check this always reverses detection. For a successful
path every earlier check boundary is decisive as well.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Atom Path literals read history valid level join finish literals_eval
  join_law finish_law boundary location invert by_horizon accepts history_length)
open Ray (Table State)
open Feedback.Control (Level low)
open Feedback.Control.Cross (Program cost eval add compose letter)
open Feedback.Wall (detector)

variable {m h d : Nat} {shorten : Bool} {p : Table m} {s : State m} {u v : List (Path m)}
  {a b : List (Atom m)}

def before (shorten : Bool) (p : Table m) (s : State m) (u : List (Path m)) (a : List (Atom m)) :=
  scan shorten p s u++literals (read p s.x s.y) a

def after (shorten : Bool) (p : Table m) (s : State m) (b : List (Atom m)) (v : List (Path m)) :=
  literals (read p s.x s.y) b++(join++(scan shorten p s v++finish))

theorem partition (p : Table m) (s : State m) (h : Nat) :
    ∃ u v, pool s.pc h=u++history p s h::v :=
  List.mem_iff_append.mp (member_history p s h)

private theorem losers (e : pool s.pc h=u++history p s h::v) :
    u.any (valid p s)=false ∧ v.any (valid p s)=false := by
  have n := distinct s.pc h
  rw [e,List.Nodup,List.pairwise_append] at n
  have miss (w : Path m) (f : w ∈ pool s.pc h) (g : valid p s w=true) := ((accepts p s ((Paths.member _ _).mpr (sound f).1)).mp g).1
  constructor <;> apply Bool.eq_false_iff.mpr <;> rw [Ne,List.any_eq_true]
  · rintro ⟨w,l,g⟩
    exact n.2.2 w l _ (List.mem_cons_self) (miss w (by rw [e];simp [l]) g)
  rintro ⟨w,l,g⟩
  exact (List.pairwise_cons.mp n.2.1).1 w l (miss w (by rw [e];simp [l]) g).symm

private theorem cut (e : pool s.pc h=u++history p s h::v)
    (g : clause shorten s.pc (history p s h)=a++b) :
    tape shorten p s h=before shorten p s u a++after shorten p s b v := by
  simp only [tape,e,before,after,scan,List.flatMap_append,List.flatMap_cons,
    block,g,literals,List.append_assoc]

private theorem remaining (e : v.any (valid p s)=false) (ok : Bool) :
    eval (after shorten p s b v) (level false ok+2)=
      if (!ok && b.all (read p s.x s.y)) then 0 else 2 := by
  have f : level false ok+2=level false (!ok) := by cases ok <;> decide
  rw [after,f,compose,literals_eval,compose,(join_law _ _).2,Bool.false_or,
    compose,scan_eval,e,Bool.or_false,(finish_law _).2]

theorem critical (padOK : Feedback.Control.Cross.Clear (tape shorten p s h) d)
    (e : pool s.pc h=u++history p s h::v)
    (g : clause shorten s.pc (history p s h)=a++b) :
    let first := before shorten p s u a
    let rest := after shorten p s b v
    let z := layout shorten p s h d
    let ok := a.all (read p s.x s.y)
    run z (546*cost first+1) (location rest d)=(!ok) ∧
      ∀ t, detector.fires (run (invert z first rest d) t) ↔
        546*cost first+1+t=13*(42*duration shorten s.pc h+d)+4 ∧
          ok=false ∧ b.all (read p s.x s.y)=true := by
  obtain ⟨n,m'⟩ := losers e
  have u₀ : eval (before shorten p s u a) 2=level false (a.all (read p s.x s.y)) := by
    rw [before,show (2:Level)=level false true by rfl,compose,scan_eval,n,literals_eval]
    simp
  have v₀ := remaining (shorten:=shorten) (b:=b) m' (a.all (read p s.x s.y))
  have g₀ := ready padOK
  rw [cut e g] at g₀
  have head : ∃ q w, after shorten p s b v=letter q::w := by
    cases b with
    | nil => exact ⟨2,_,rfl⟩
    | cons i b => exact ⟨0,_,rfl⟩
  have f : low (eval (after shorten p s b v) (eval (before shorten p s u a) 2+2))=false := by
    rw [u₀,v₀];split <;> decide
  have y := boundary g₀ head f
  rw [u₀,v₀] at y
  have c := timing shorten p s h
  rw [cut e g,add] at c
  dsimp only
  rw [layout,cut e g]
  refine ⟨y.1.trans (by cases a.all (read p s.x s.y) <;> decide),?_⟩
  intro t
  rw [y.2 t,Feedback.Control.Cross.distance]
  apply and_congr (by omega)
  cases a.all (read p s.x s.y) <;> cases b.all (read p s.x s.y) <;> decide

theorem reverse (shorten : Bool) (p : Table m) (s : State m) (h : Nat) :
    ∃ first rest, tape shorten p s h=first++rest ∧
      (run (installed shorten p s h) (546*cost first+1) (location rest (pad shorten s.pc h))=false ↔
        detector.eventually (installed shorten p s h)) ∧
      ∀ t, detector.fires (run (invert (installed shorten p s h) first rest (pad shorten s.pc h)) t) ↔
        546*cost first+1+t=deadline shorten s.pc h ∧ ¬detector.eventually (installed shorten p s h) := by
  obtain ⟨u,v,e⟩ := partition p s h
  let a := clause shorten s.pc (history p s h)
  have g : clause shorten s.pc (history p s h)=a++[] := (List.append_nil _).symm
  have v₀ := critical (uniform shorten p s h) e g
  have f : detector.eventually (installed shorten p s h) ↔ a.all (read p s.x s.y)=true := by
    unfold a
    rw [clause_ok]
    rw [bounded,← by_horizon,accepts p s ((Paths.member h _).mpr (history_length _ _ _))]
    simp
  refine ⟨_,_,cut e g,?_,?_⟩
  · rw [f,launch,v₀.1,Bool.not_eq_false']
  intro t
  rw [f,launch,v₀.2 t,deadline,extent]
  simp

end Rule30.Two.Reach.Pool
