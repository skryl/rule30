import Rule30.TagRelayApexSelvedgeLatchCheck

/-!
Four ticks after message arrival, site 217 equals the bit stored in
phases 14 and 15. Setting just that site selects the corresponding
phase for the next visit, whatever the previous value. All later
western controls survive the change.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Latch
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fir (view view_run)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Ruler (frame)
open Routing.Op (LeftEq)
set_option Elab.async false

def contact (x : Row) := run x 17486 217
def put (x : Row) (d : Bool) : Row := fun j => if j=217 then d else run x 17486 j
def saved (x : Row) (d : Bool) := run (put x d) 496

variable {x y z : Row} {s d : Bool}

theorem only (x : Row) (d : Bool) (j : Int) :
    put x d j≠run x 17486 j ↔ j=217 ∧ d≠contact x := by
  by_cases h : j=217
  · simp [h,contact,put]
  simp [h,put]

theorem untouched (x : Row) : put x (contact x)=run x 17486 := by
  funext j
  simp [put,contact]
  intro h
  rw [h]

private theorem window (g : Ready x (issue 15 y) (slot s)) :
    Has (view (run x 17486) (-151)) 0 399 (early s) := by
  obtain ⟨b,a⟩ := Apex.Flip.received g
  let w := view (run x 17482) 214
  have p : Has w (-369) 369 landPatch := by
    intro j l
    have h : w (-369+j)=supply (carry 15 y) (-369+j) := b _ (by omega)
    rw [h,supply,Direct.install,if_neg (by omega)]
    rw [show ((-369:Int)+j+↑(369:Nat)).toNat=j by omega]
  have q : Has w (-369+↑(369:Nat)) 38 (message (slot s)) := a
  have e := (p.append q).after (m:=399) 4 (by decide)
  intro j h
  have d := e j h
  dsimp only [w] at d
  rw [view_run,←run_add,view] at d
  rw [early,seed,d,view]
  congr 1
  omega

theorem measured (g : Ready x (issue 15 y) (slot s)) : contact x=s :=
  ((window g) 368 (by decide)).symm.trans (bit s)

private theorem input (g : Ready x (issue 15 y) (slot s)) (d : Bool) :
    Has (view (put x d) (-151)) 0 399 (patch s d) := by
  unfold patch
  split
  · rename_i e
    have f := untouched x
    rw [measured g] at f
    rw [←e,f]
    exact window g
  · rename_i e
    have a := Recurrent.changed (window g) 368
    have b : view (put x d) (-151)=
        Recurrent.toggle (view (run x 17486) (-151)) (0+↑(368:Nat)) := by
      funext j
      rw [Recurrent.toggle,view,view,put]
      by_cases h : j=368
      · subst j
        rw [if_pos (by decide),if_pos (by decide)]
        have v : run x 17486 (-151+368)=s := measured g
        rw [v]
        exact (by decide : ∀a b : Bool, a≠b → b=(!a)) s d e
      rw [if_neg (by omega),if_neg (by omega)]
    rwa [b]

private theorem edge {a c n t : Nat} (e : Receiver.history a c n=true) (l : t<n)
    (j : Nat) (p : j<2) : (evolve a t).testBit j=(c >>> (2*t)).testBit j := by
  induction n generalizing a c t with
  | zero => omega
  | succ n ih =>
    rw [Receiver.history,Bool.and_eq_true] at e
    cases t with
    | zero =>
      have z := congrArg (fun k : Nat => k.testBit j) (beq_iff_eq.mp e.1)
      simpa [evolve,Nat.testBit_and,p] using z
    | succ t =>
      rw [evolve,ih e.2 (by omega),←Nat.shiftRight_add,show 2+2*t=2*(t+1) by omega]

private theorem checked (g : Ready x (issue 15 y) (slot s)) (d : Bool) :
    let a := view (put x d) (-151)
    Has (frame a 256) 0 (span (preSpin d)) (code (preSpin d)) ∧
    ∀t,t<256 → ∀j : Nat,j<2 →
      frame a t j=((edges >>> 8) >>> (2*t)).testBit j := by
  obtain ⟨h,_,v⟩ := verified s d
  have w := (Sixteen.Ending.begin (input g d)).advance v
  exact ⟨w.1,fun t l j p => (w.2 _ l _ p).trans (edge h l _ p)⟩

private theorem west {n : Nat} (a : LeftEq x y)
    (e : ∀t,t<n → ∀j : Nat,j<2 → frame x t j=frame y t j) :
    LeftEq (frame x n) (frame y n) := by
  induction n with
  | zero => rw [Ruler.origin,Ruler.origin];exact a
  | succ n ih =>
    have b (j : Int) (h : j<2) : frame x n j=frame y n j := by
      by_cases p : j<0
      · exact ih (fun t l => e t (by omega)) j p
      have r := e n (by omega) j.toNat (by omega)
      rwa [show (j.toNat:Int)=j by omega] at r
    intro j h
    rw [Ruler.add,Ruler.add y,Rotor.tick,Rotor.tick,b _ (by omega),b _ (by omega),b _ (by omega)]

private theorem shifted (x : Row) :
    frame (view x (-151)) 256=view (run x 256) 105 := by
  funext i
  rw [frame,view_run,view,view]
  congr 1
  omega

theorem written (g : Ready x (issue 15 y) (slot s)) (d : Bool) :
    Ready (view (run (put x d) 256) 105) (carry 15 y) (preSpin d) := by
  have u := checked g d
  have v := checked g (contact x)
  dsimp only at u v
  rw [untouched] at v
  have e : LeftEq (view (put x d) (-151)) (view (run x 17486) (-151)) :=
    fun i h => if_neg (by omega)
  have w := west (n:=256) e (fun t l j p => (u.2 t l j p).trans (v.2 t l j p).symm)
  rw [shifted,shifted,←run_add] at w
  have z := home.arrived (n:=distance 15) (y:=carry 15 y) g (Apex.far 15)
  have r : LeftEq (view (run x (17486+256)) 105) (carry 15 y) := z.base
  refine ⟨w.trans r,?_⟩
  rw [←shifted]
  exact u.1

theorem stored (g : Ready x (issue 15 y) (slot s)) (d : Bool) :
    Ready (saved x d) y (slot d) := by
  have z := Holly.Home.Sixteen.Ready.after (k:=15) (y:=y) (written g d)
  have e : Holly.Home.Sixteen.orbit (view (run (put x d) 256) 105) 15=saved x d := by
    funext j
    rw [Holly.Home.Sixteen.orbit,view_run,←run_add,view,view,saved]
    congr 1
    omega
  rwa [e,read] at z

theorem quiet (x : Row) (d : Bool) (t : Nat) (l : t≤496) :
    run (put x d) t sensor=run x (17486+t) sensor := by
  rw [run_add]
  apply light_cone
  intro i _ h
  exact if_neg (show i≠217 by unfold sensor at h;omega)

end Rule30.TagRelay.Apex.Selvedge.Latch
