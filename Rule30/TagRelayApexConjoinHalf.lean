import Rule30.TagRelayApexConjoinHalfApply

/-! Reading or changing either arithmetic output leaves the entire
western continuation intact. Each of the nine comparisons returns
to the corresponding live Bobbin queue in the same time. -/
namespace Rule30.TagRelay.Apex.Conjoin.Half
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (Ready orbit span code phase)
open Rule30.Packet (Has evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {x y : Row} {i d : Value}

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

private theorem coherent {t : Nat} (g : LeftEq x y)
    (w : ∀b,b<t → ∀j : Nat,j<2 → Ruler.frame x b j=Ruler.frame y b j) :
    LeftEq (Ruler.frame x t) (Ruler.frame y t) := by
  induction t with
  | zero => rwa [Ruler.origin,Ruler.origin]
  | succ t ih =>
    have p := ih fun b l => w b (by omega)
    have a (j : Int) (l : j<2) : Ruler.frame x t j=Ruler.frame y t j := by
      by_cases h : j<0
      · exact p j h
      simpa only [Int.toNat_of_nonneg (by omega : 0≤j)] using
        w t (by omega) j.toNat (by omega)
    intro j l
    rw [Ruler.add,Ruler.add]
    change Rule30.step (Ruler.frame x t) (j+1)=Rule30.step (Ruler.frame y t) (j+1)
    rw [Rule30.step,Rule30.step,a _ (by omega),a _ (by omega),a _ (by omega)]

private theorem inspect (l : LeftEq x (Key6.supply y)) (m : Has x 0 38 (message (src i))) :
    Has (Ruler.frame (view x (-369)) 112) 0 239 (before i) := by
  have p : Has x (-369) 369 Key6.patch := by
    intro j t
    rw [l _ (by omega),Key6.supply,Direct.install,if_neg (by omega)]
    congr 1;omega
  have q : Has x (-369+↑(369:Nat)) 38 (message (src i)) := m
  have c : Has (view x (-369)) 0 407 (join 1 369 Key6.patch (message (src i))) := by
    intro j t
    rw [view,Int.zero_add]
    exact (p.append q) j t
  exact ((Sixteen.Ending.begin c).advance (first i)).1

theorem observed (g : Ready x (Key6.finish.issue 1 y) (src i)) :
    Has (run x 16614) (-141) 239 (before i) := by
  have l := message_at g (far 1)
  have p := inspect (y:=carry 1 y) l.1 l.2
  intro j t
  rw [p j t,Ruler.frame,view_run,view_run,←run_add,view,view]
  rw [show distance 1=1298 by rfl]
  congr 1 <;> omega

private theorem travel (g : Has x (-138) 233 (after i d)) :
    Has (Ruler.frame (view x (-138)) 145) 0 (span (finish d)) (code (finish d)) ∧
    ∀b,b<145 → ∀j : Nat,j<2 → Ruler.frame (view x (-138)) b j=
      ((Key6.edges >>> 230) >>> (2*b)).testBit j := by
  have p : Has (view x (-138)) 0 233 (after i d) := by
    simpa only [Has,view,Int.zero_add] using g
  have e := (Sixteen.Ending.begin p).advance (final i d).2
  exact ⟨e.1,fun b l j h => (e.2 b l j h).trans (edge (final i d).1 l j h)⟩

private theorem shift (x : Row) :
    Ruler.frame (view x (-138)) 145=view (run x 145) 7 := by
  funext j
  rw [Ruler.frame,view_run,view,view]
  congr 1;omega

theorem unchanged (g : Has x (-141) 239 (before i)) (d : Value) :
    LeftEq (view (run (write x d) 145) 7) (view (run x 148) 7) := by
  have p := travel (written g d)
  have v := travel (written g i)
  rw [stable g] at v
  have e := coherent (t:=145) (fixed_lower x d)
    (fun b l j h => (p.2 b l j h).trans (v.2 b l j h).symm)
  rw [shift,shift,←run_add] at e
  exact e

theorem routed (g : Ready x (Key6.finish.issue 1 y) (src i)) (d : Value) :
    Ready (view (run (write (run x 16614) d) 145) 7) (carry 1 y) (finish d) := by
  have h := observed g
  have p := (travel (written h d)).1
  rw [shift] at p
  have q := Key6.finish.arrived (y:=carry 1 y) g (far 1)
  have l := unchanged h d
  rw [←run_add] at l
  exact ⟨l.trans q.base,p⟩

theorem restored (g : Ready x (Key6.finish.issue 1 y) (src i)) (d : Value) :
    Ready (run (write (run x 16614) d) 161) y (label 7 (root d)) := by
  have p := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=1) (y:=y) (routed g d)
  have e (z : Row) : orbit (view (run z 145) 7) 1=run z 161 := by
    funext j
    rw [orbit,view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e,show phase (finish d) 1=label 7 (root d) from
    (by decide +kernel : ∀r,phase (finish r) 1=label 7 (root r)) d] at p
  exact p

end Rule30.TagRelay.Apex.Conjoin.Half
