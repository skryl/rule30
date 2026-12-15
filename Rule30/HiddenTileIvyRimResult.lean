import Rule30.HiddenTileIvyRimGate

/-! Full stationary examples. The same program handles all four
literal initial packets. The unedited two-ones run alternates
the neighboring data while keeping an exact periodic trace. -/
namespace Rule30.HiddenTile.Ivy.Rim.Reserve
open Twig (state input)
open Fifo (feed line table tape fits Word)
open Fifo.Reserve (program rule long longUnary short shortUnary single full)

variable {x y : Row} {k n : Nat}

theorem secureTap (g : Loaded x (program n) [true,true]) (k : Nat) :
    Safe (run x) k (spare n k) := by
  apply g.safe (longUnary n).fits
  rw [long,full,spare]
  split <;> simp_all

theorem shorter (g : Loaded x (program n) [true]) (a : k≤n) :
    Safe (run x) k false := by
  apply g.safe (shortUnary n).fits
  rw [short,single,if_pos a]
  rfl

theorem earlier (g : Loaded x (program n) [true]) (h : Loaded y (program n) [true,true]) (a : k≤n)
    (u : Nat) (l : u<24520) : run x (period*k+u) 1=run y (period*k+u) 1 := by
  have v := Ready.stage g k
  have w := Ready.stage h k
  rw [Fifo.stateAt (shortUnary n).fits,short,single,if_pos a] at v
  rw [Fifo.stateAt (longUnary n).fits,long,full,if_neg (by
    rw [Nat.mod_eq_of_lt (by omega : k<n+2)]
    omega)] at w
  rw [snapshot,snapshot]
  exact neighborhood (b:=false) (c:=true) v w l

theorem initialEmpty (g : Loaded x (program n) []) :
    Break (run x) (feed (program n)) 0 ∧ ∀k,queue (run x) k=[] := by
  have h (k : Nat) : line (program n) [] k=[] := Fifo.line.done (k:=0) rfl (by omega)
  have c : Fifo.Unary (program n) [] := fun k => Or.inl (h k)
  exact ⟨g.halts c (fun k => iff_of_true (h k) (by omega)),fun k => (g.tape c.fits k).trans (h k)⟩

theorem compare (g : Loaded x (program n) [true]) (h : Loaded y (program n) [true,true]) :
    (∀t,t<mark (n+1) → run x t 0=run y t 0) ∧
    Open (run x) (n+1) true ∧ Open (run y) (n+1) false := by
  have z := terminal g
  have u : ∀k,Beat (run y) (feed (program n)) k :=
    fun k => Ready.beat h (occupied (longUnary n) (fun e => Fifo.Reserve.runs _ ⟨k,e⟩))
  refine ⟨fun t l => (z.1 t l).trans (beatAll u t).symm,?_,?_⟩
  · have e := g.gate (shortUnary n) (n+1)
    rw [short,single,if_neg (by omega)] at e
    exact e
  have e := h.gate (longUnary n) (n+1)
  rw [long,full,Nat.mod_eq_of_lt (by omega),if_pos rfl] at e
  exact e

theorem replayLoss (g : Loaded x (program n) [true,true]) (a : k%(n+2)≤n)
    (l : n+2≤endAt n k) :
    FirstLoss (drop x k) (n+2) (mark (endAt n k-(n+2))) :=
  (switched g a).1.loss (Fifo.cyclic _) l

theorem experiment (n : Nat) :
    ∃e : Encoding,pins e ∧
      (∀w,fits w → ∀k,queue (run (e.row w)) k=line (program n) w k) ∧
      (let r := run (e.row [])
       Break r (feed (program n)) 0 ∧ ∀k,queue r k=[]) ∧
      (let r := run (e.row [true])
       let x := e.row [true,true]
       Cyclic (run x) 0 (period*(n+2)) ∧
       (∀t,t<mark (n+1) → r t 0=run x t 0) ∧
       Open r (n+1) true ∧ Open (run x) (n+1) false ∧
       (∀k,k≤n → Safe r k false) ∧
       (∀k,Safe (run x) k (spare n k)) ∧
       ∀k,k%(n+2)≤n →
         Break (drop x k) (feed (program n)) (endAt n k) ∧
         ∀u,queue (drop x k) (k+1+u)=(if u<n-k%(n+2) then [true] else [])) := by
  obtain ⟨e,a,w⟩ := installation (program n)
  have h := w [true,true]
  have d := compare (w [true]) h
  exact ⟨e,a,fun s v => (w s).tape ((Fifo.Reserve.guarded n).all v),initialEmpty (w _),
    continuing h,d.1,d.2.1,d.2.2,fun _ => shorter (w _),secureTap h,
    fun _ q => ⟨(switched h q).1,fun u => ((switched h q).2 u).1⟩⟩

end Rule30.HiddenTile.Ivy.Rim.Reserve
