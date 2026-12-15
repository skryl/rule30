import Rule30.TwoSixValveEcho

/-!
The one-site measurement gives the parity of the next active
record. It is ready by the very next instruction boundary on
both trajectories. The proof does not use absolute phase dates.
-/
namespace Rule30.Two.Six.Valve.Echo
open Relay (Live Port stage station placement port)
open Ray (Table)
open Ray.Field (Board Calibrated)
open Log (Holds address Entry labels cell)

structure Carries (p : Port) (d : Nat) (b : Bool) : Prop where
  low : p.row.read p.start=d.testBit 0
  middle : p.mi=d.testBit 1
  high : p.hi=d.testBit 2
  valid : ∀ e, Calibrated (p.input e)
  first : ∀ e, (p.input e).read 0=b

variable {m o a b c : Nat} {s : Board} {w xs tail : List Nat}

theorem stored (h : Holds s o w) (l : 10≤address o w.length) (r : Head s)
    (mode : Mode) (u : a<6) (v : b<6) (z : c<6) :
    Carries (port s o mode a b c) (gate mode a b c) (s.read 0) := by
  have g : gate mode a b c<7 := Nat.lt_trans (bounded mode u v) (by decide)
  have q := h.write g
  have k := Relay.safe q (r.after h.good _) (by omega)
  have f := h.kept (j:=0) (gate mode a b c) (by omega)
  rw [Relay.wired h l r mode u v z]
  constructor
  · exact (Relay.fixed q).1
  · rfl
  · rfl
  · intro e
    cases e
    · exact q.good
    · exact k
  intro e
  cases e
  · exact f
  · exact (Relay.initial q.good k (by omega : 0<address o w.length)).trans f

theorem at_stage (h : Holds s o (w++(b::xs)++tail)) (a : Allowed (b::xs))
    (l : 10≤address o (w++(b::xs)++tail).length) (r : Head s) (mode : Mode) :
    Carries (stage s o mode w.length xs.length).out (data (sweep mode 0 (b::xs)) 0)
      (s.read 0) := by
  have x : cell s o w.length=b := by
    rw [h.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_refl _)]
    simp
  have y : (if xs.length=0 then 0 else cell s o (w.length+1))=data xs 0 := by
    cases xs with
    | nil => rfl
    | cons c xs =>
      rw [if_neg (by simp),h.word _ (by simp),List.getElem_append_left (by simp),
        List.getElem_append_right (by omega)]
      simp [data,Nat.add_sub_cancel_left]
  simp only [stage,x,y]
  exact stored h l r mode (by decide) (show b<6 from a 0) (show data xs 0<6 from a 1)

variable {p : Table m} {z : Entry m}

theorem loaded (h : Live s p z) :
    Carries (station s).out (data (Finite.step p z).2 0) (s.read 0) := by
  obtain ⟨w,_,a⟩ := h.ready.data.old
  let q := select z.1 (data z.2 0) (p z.1)
  let t := Log.send s (Ray.ROM.length m) (labels q.1)
  have f := a.sent (Log.label_legal q.1)
  obtain ⟨k,_,_,d⟩ := f.time
  have b : Head t := by unfold t;rw [d];exact h.head.after a.good _
  have x : Holds t (Ray.ROM.length m) ((w++labels z.1)++z.2++labels q.1) := by
    rw [List.append_assoc w]
    exact f.result
  have u := Relay.positive a h.ready.data.ok q.1
  have v : 0<Ray.ROM.length m := by unfold Ray.ROM.length;omega
  have y : t.read 0=s.read 0 := f.keep _ (by unfold address;omega)
  rw [(placement h a).1,←y]
  change Carries (stage t (Ray.ROM.length m) q.2 (w++labels z.1).length (z.2.length-1)).out
    (data (sweep q.2 0 z.2) 0) (t.read 0)
  obtain ⟨g,l⟩ := h.ready.data.ok
  generalize z.2=xs at x u g l ⊢
  cases xs with
  | nil => simp at g
  | cons i xs => exact at_stage x l u b q.2

theorem parity (h : Live s p z) (e : Bool) :
    read (station s).out e=(data (Relay.next p z e).2 0).testBit 0 := by
  rw [output,(loaded h).low]
  have g := (h.ready.data.ok.step p).1
  have l := (h.ready.data.ok.step p).2 0
  simp only [Relay.next,Relay.adjust]
  generalize (Finite.step p z).2=xs at g l ⊢
  cases xs with
  | nil => simp at g
  | cons i xs =>
    exact (show ∀ i : Fin 6, ∀ e : Bool, (i.val.testBit 0 ^^ e)=
      (Relay.value i.val e).testBit 0 by decide) ⟨i,l⟩ e

theorem early (h : Live s p z) (e : Bool) :
    ∃ j, time (station s).out≤j ∧ Relay.step s e=((station s).out.input e).after j := by
  obtain ⟨a,j,b,f⟩ := (Relay.cycle h).feedback e
  refine ⟨j,?_,f⟩
  have v : 0<Ray.ROM.length m := by unfold Ray.ROM.length;omega
  have g := loaded h
  have u := g.valid e
  have z := (bounds (station s).out.row.row (place (station s).out)).2
  have t : time (station s).out≤2 := z
  by_cases y : j=1
  · have r := (a.ready.rom _ v).trans ((h.ready.rom _ v).symm.trans (g.first e).symm)
    rw [f,y,Board.read,u.stable] at r
    have d := (u.rays 0).1
    rw [Nat.one_mul,Nat.pow_zero] at d
    exact False.elim (d r)
  omega

end Rule30.Two.Six.Valve.Echo
