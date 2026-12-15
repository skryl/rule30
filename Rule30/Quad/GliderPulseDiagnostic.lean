import Rule30.Quad.GliderPulseRestore

/-! Retain the entire observation history before the one-cell
intervention. Even windows straddling that tick are ruled out. -/
namespace Rule30.Quad.Glider.Pulse
open Ruler Packet
open Branch (Block)
open Fetch (Memory input code slot arrival)
open Lamp.Block (total)

def altered (x : Row) (t n : Nat) :=
  if n<t+1035 then run x n (-1757)
  else run (Fetch.restore x t) (n-(t+1035)) (-1757)

def pulseAt (f : Nat → Bool) (s : Nat) :=
  ∀ i : Fin 12,f (s+i.val)=(1521:Nat).testBit i.val

def result (f : Nat → Bool) (s : Nat) (q : Bool) :=
  pulseAt f s ∧ f (s+12)=q ∧ ∀ u<s,¬pulseAt f u

private theorem untouched (x : Row) (d : Nat) (k : Int) (h : k+↑d< -423) :
    run (Courier.set x (-423) true) d k=run x d k := by
  induction d generalizing k with
  | zero => rw [run,run,Courier.set,if_neg (by omega)]
  | succ d ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem unchanged (x : Row) (t n : Nat) (g : n<t+2369) :
    altered x t n=run x n (-1757) := by
  rw [altered]
  split
  · rfl
  rw [Fetch.restore,untouched _ _ _ (by omega),←run_add,Nat.add_sub_of_le (by omega)]

theorem diagnostic (w : Block) (m : Memory) (d : Nat) (z : total w= -(d:Int))
    (a : (m d).a=false) (b : (m d).b=true) (c : (m d).c=true) (e : (m d).d=true) :
    let x := input w m
    let t := arrival w.length d
    first x (t+5504) false ∧ run x (t+1035) (-423)=false ∧
    result (altered x t) (t+5685) true := by
  have g := (Fetch.located w m d (by have := Threshold.lowerBound w;omega)).1
  have f := selected w m d z c e
  rw [Fetch.Record.control,a,b] at f
  change first (input w m) (arrival w.length d+5504) false at f
  obtain ⟨u,v⟩ := Fetch.schedule w m d d z (Nat.le_refl _)
  have r := restored g a b c e
    (by simpa [Fetch.delay] using u)
    (by rw [Fetch.startRay,(Fetch.totals _ _).1];simpa [Fetch.offset,Fetch.delay,Fetch.address] using v)
  have ol := (Fetch.redirect w m d z a b).1
  let t := arrival w.length d
  let x := input w m
  change first (Fetch.restore x t) 4650 true at r
  refine ⟨f,ol,?_,?_,?_⟩
  · intro i
    rw [altered,if_neg (by omega),show t+5685+i.val-(t+1035)=4650+i.val by omega]
    exact r.1.1 i
  · rw [altered,if_neg (by omega),show t+5685+12-(t+1035)=4650+12 by omega]
    exact r.1.2
  intro s l h
  by_cases early : s<t+1035
  · apply f.2 s (Nat.zero_le _) (by unfold t at early;omega)
    intro i
    have y := h i
    rwa [unchanged _ _ _ (by omega)] at y
  apply r.2 (s-(t+1035)) (Nat.zero_le _) (by omega)
  intro i
  have y := h i
  rwa [altered,if_neg (by omega),show s+i.val-(t+1035)=s-(t+1035)+i.val by omega] at y

end Rule30.Quad.Glider.Pulse
