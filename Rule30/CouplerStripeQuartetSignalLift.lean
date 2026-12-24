import Rule30.CouplerStripeQuartetSignalTrace

/-! Every higher tap independently carries a record of the loaded
word. Its target distinguishes both the word and the location of
that tap, even when two trajectories use different locations. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap span dest fromTime beyond known)
variable {d : Data} {x y : Row} {s t n m : Nat} {w z : Nat → Bool} {q r : Bool}

def ready (x y : Row) (s t m : Nat) :=
  max (time x s m-s) (time y t m-t)

def stream (x : Row) (s m : Nat) := reg x (dest x s m) s

def Match (x y : Row) (s t n m : Nat) (w z : Nat → Bool) (q r : Bool) :=
  dest x s m=dest y t m ∧ Same n w z q r

theorem eastern (h : installed x s n w q) (l : n≤m) : tap n≤dest x s m := by
  rcases Nat.eq_or_lt_of_le l with a|a
  · rw [←a,known h];exact Nat.le_refl _
  exact Nat.le_of_lt (beyond h a)

theorem lift (c : d.Known) (p : Ranked d)
    (h : installed x s n w q) (g : installed y t n z r)
    (l : n≤m) (e : ¬Match x y s t n m w z q r) :
    Responds (stream x s m) (stream y t m) (ready x y s t m) (2*span m) := by
  apply compare c p (newEngine h m) (newEngine g m) _ _ h g
    (by have a := eastern h l;omega) (by have a := eastern g l;omega)
  · intro f
    exact e ⟨by have a := f.1;omega,f.2⟩
  · unfold ready time
    omega
  unfold ready time
  omega

theorem isolate {f g : Stream} {b L : Nat}
    (h : Responds f g b L) (u : Nat) (a : b≤u) :
    (∃i,u≤i ∧ i<u+L ∧ f i≠g i) ∧ (∃j,u≤j ∧ j<u+L ∧ delta f j≠delta g j) := by
  obtain ⟨i,p,v,y,_⟩ := h u a true
  obtain ⟨j,l,t,w,k⟩ := h u a false
  refine ⟨⟨i,p,v,?_⟩,⟨j,l,t,?_⟩⟩
  · intro same
    rw [same,Bool.xor_self] at y
    contradiction
  exact (show ∀a b c d : Bool,(a ^^ b)=false → (c ^^ d)=true →
    (a ^^ c)≠(b ^^ d) by decide) _ _ _ _ w k

theorem identify (c : d.Known) (p : Ranked d)
    (h : installed x s n w q) (g : installed y t n z r)
    (l : n≤m) (u : Nat) (a : ready x y s t m≤u)
    (e : (∀i,u≤i → i<u+2*span m → stream x s m i=stream y t m i) ∨
        (∀i,u≤i → i<u+2*span m → delta (stream x s m) i=delta (stream y t m) i)) :
    Match x y s t n m w z q r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨⟨i,f,b,j⟩,⟨v,k,o,d⟩⟩ := isolate (lift c p h g l bad) u a
  exact e.elim (fun z => j (z i f b)) (fun z => d (z v k o))

theorem acts (c : d.Known) (p : Ranked d)
    (h : installed x s n w q) (g : installed y t n z r)
    (l : n≤m) (e : ¬Same n w z q r) (u : Nat) (a : ready x y s t m≤u) :
    let k : Int := ↑(dest x s m)
    let j : Int := ↑(dest y t m)
    ∃i,u≤i ∧ i<u+2*span m ∧ Split x y k j (s+i) (t+i) ∧
      (Retains x k (s+i+1) ↔ ¬Retains y j (t+i+1)) := by
  obtain ⟨i,b,f,v⟩ := (lift c p h g l (fun y => e y.2)).writes u a
  exact ⟨i,b,f,v,v.choose.1⟩

end Rule30.WriteChain.Quartet.Signal
