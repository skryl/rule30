import Rule30.ForwardBeatStop

/-!
Every physical digit write overlaps one complete sample pair.
It cannot produce the transition. Both readings are finished
before the writer walker makes its first return.
-/
namespace Rule30.ForwardBeat
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (Desk coast level scale)
open ForwardRhythm (Edge Track Active Write Trip outbound gain rest)
open ForwardLocal (now)

variable {p : Program} {O n t u : Nat} {w : Word} {b : Bool} {i : Int}
  {z y : Edge} {x : Desk}

theorem quiet (g : Track p O n w z) (h : Active p O true n w x i) (a : Above p n w x)
    (l : Trip (data p).length z 0 2 (outbound b) (now (data p).length x) u) :
    Inside (data p).length z x u false := by
  let d := (data p).length
  let q := budget d (scale n w)
  obtain ⟨r,s,k,e,f,_⟩ := ForwardBeat.split g
  obtain ⟨j,m⟩ := h.between
  obtain ⟨t',_⟩ := g.trips b j m (show now d x+gain b*q=now d x+gain b*q from rfl)
    (show now d x+gain b*q+rest b*q=now d x+gain b*q+rest b*q from rfl)
  have v := g.early
  have r' : now d x≤r := opening g h k
  have B : s<u := by
    rw [l.unique t']
    unfold q d
    cases b <;> simp [gain] <;> omega
  refine ⟨r,s,_,k,r',by omega,B,?_⟩
  have u' : s-now d x=(r-now d x)+4*q := by
    unfold q d at *
    omega
  have M : see d x s=see d x r := by
    rw [see,see,u']
    exact a.same h.ready _
  change blink (see d x r) (see d x s)=false
  simp [M,blink]

theorem write (g : Track p O n w z) (h : Active p O true n w x i) (a : Above p n w x)
    (l : Write (data p).length z b x t y) :
    let d := (data p).length
    Inside d z x (now d (coast d x t)) false ∧ Track p O n (w++[b]) y ∧
      Active p O true n (w++[b]) (coast d x t) i ∧ Above p n (w++[b]) (coast d x t) := by
  obtain ⟨_,_,r,m,_,f⟩ := g.write h b
  obtain ⟨rfl,rfl⟩ := l.unique r
  obtain ⟨_,v,k,_⟩ := l
  exact ⟨(quiet g h a v).extend (Nat.le_of_lt k.forward),m,f,a.put b⟩

end Rule30.ForwardBeat
