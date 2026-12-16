import Rule30.WatchHeadCanalMeterThirteenLinkStep

/-! Read every source command at the sender. The last three
boot views allow the different fixed padding of this installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Two (Data)
open Cycle (date)

def view (y : Nat → Row) (k : Nat) :=
  if k<8 then localTape (y k) 0 k else Cycle.readAt y k

def Aligned (y : Nat → Row) (p : Data) :=
  ∀k,Cycle.Covers p k → view y k=(Cycle.current p k).tape

variable {x : Row} {p : Data} {d : Int} {t : Nat}

theorem Start.origin (a : Start x d p) : Start (near x d) 0 p := by
  refine ⟨?_,?_⟩
  · intro i;rw [near,show d+(0-↑i)=d-↑i by omega,a.1]
  intro i l
  rw [near,show d+(0+1+↑i)=d+1+↑i by omega]
  exact a.2 _ l

theorem Start.real (a : Start x d p) (l : t≤11) : At (run x t) d (ordinary p) t := by
  rw [←Link.real x d p]
  exact tracking (by rw [dataCase];exact a) l

theorem Start.pins (a : Start x 0 p) :
    Two.input x=p ∧ Two.first (run x 1)=p ∧ Two.written (run x 2)=p := by
  obtain ⟨_,v,s,r⟩ := a.real (t:=1) (by decide)
  obtain ⟨_,w,t,u⟩ := a.real (t:=2) (by decide)
  obtain ⟨f,g,h⟩ := Link.pins p.1 p.2
  have b : v.testBit 6=run x 1 7 := r 6 (by decide)
  have c : v.testBit 8=run x 1 9 := r 8 (by decide)
  have m : w.testBit 5=run x 2 6 := u 5 (by decide)
  have n : w.testBit 9=run x 2 10 := u 9 (by decide)
  have i : (base p).testBit 5=x 6 := a.2 5 (by decide)
  have j : (base p).testBit 9=x 10 := a.2 9 (by decide)
  rw [Two.input,Two.first,Two.written,←b,←c,←m,←n,←i,←j]
  exact ⟨f,g v s,h w t⟩

theorem Start.boot (h : Start x 0 p) (l : t<8) :
    view (run x) t=(Cycle.current p t).tape := by
  obtain ⟨_,z,e,r⟩ := h.real (t:=t) (by omega)
  rw [view,if_pos l,localTape]
  have f : (fun j : Fin 19 => run x t (0+1+↑j.val))=fun j => z.testBit j.val := by
    funext i;exact (r i.val i.isLt).symm
  rw [f]
  exact slots p.1 p.2 ⟨_,l⟩ z e

theorem Start.port (h : Start x 0 p) : Two.Port (run x 8) (Two.positive p) := by
  obtain ⟨g,z,e,r⟩ := h.real (t:=8) (by decide)
  refine ⟨g.phase (by decide),?_⟩
  intro i l
  have a : z%2^6=(if Two.positive p then 12 else 44) := portAudit p.1 p.2 z e
  rw [←a,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact r _ (by omega)

theorem index (s : Two.positive p=false) : (ordinary p).val≠3 := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> first | decide | contradiction

theorem Start.live (h : Start x 0 p) (e : Two.positive p=false) : Cycle.Waiting (run x) := by
  have b : Start x 0 (data (ordinary p)) := by rw [dataCase];exact h
  refine ⟨?_,fun j => ?_⟩
  · rw [←Link.real x 0 p]
    exact stays b (index e)
  cases j with
  | zero =>
    have g := h.port
    rw [e] at g
    exact g
  | succ k =>
    have g := locked b (index e) (t:=date (k+1)) (by unfold date;omega)
    rw [Link.real] at g
    obtain ⟨l,z,u,r⟩ := g
    have s : ∀v∈Canal.safe 6,v%2^6=44 := by decide +kernel
    rw [show (11+date (k+1))%13=6 by unfold date;omega] at u
    refine ⟨l.phase (by unfold date;omega),?_⟩
    intro i w
    change (44:Nat).testBit i=_
    rw [←s z u,Nat.testBit_mod_two_pow,decide_eq_true w,Bool.true_and]
    exact r _ (by omega)

theorem Start.stop (h : Start x 0 (true,true)) :
    Cycle.Stop (run x) 0 ∧ Cycle.Miss (run x) 21 := by
  apply Cycle.fromTwo (j:=0)
  · intro i l
    exact (h.real (t:=i) (by unfold date at l;omega)).1 3
  · exact h.port
  exact run_add _ _

theorem Start.aligned (h : Start x 0 p) : Aligned (run x) p := by
  intro i l
  by_cases e : i<8
  · exact h.boot e
  rw [view,if_neg e]
  cases v : Two.positive p
  · exact (h.live v).read v (by omega)
  have a : p=(true,true) := by
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> first | rfl | contradiction
  subst p
  exact h.stop.1.read (by omega) (l.resolve_right (by decide))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
