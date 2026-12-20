import Rule30.GridRevisitPhaseWheel

/-!
One flight preserves all four cases. The receiver below the next
section is shared between cases and is independent of the pulse.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenTile.Restart (under)
open Bridge (Arrival)
open Packet (Has evolve)
open Ruler (frame)

set_option exponentiation.threshold 1400

def Edge (z : Row) (j : Int) (l : Lane) (i : Fin 4) :=
  Arrival z j l.phase (l.state i) (l.offset i)
def Part.port (a : Part) (j : Int) := j-1194+↑a.cost
def load (a : Part) (q : Nat) (j : Int) (w : Row) : Row := fun i =>
  if i<j-1194 then under (Dock.tone (a.src.phase+13)) (a.port j) a.cost w i
  else q.testBit (i-(j-1194)).toNat

variable {z w : Row} {j : Int} {a : Part} {i : Fin 4} {q c n : Nat}

private theorem layers (g : steady a q n=true)
    (h : ∀t,t<n → Border (frame z t) j (a.src.phase+t))
    (u : Strip z (j-1194) 1194 q) :
    Strip (frame z n) (j-1194) 1194 (layer a q n) ∧
    ∀t,t<n → Border (frame z t) (j-1194) (a.src.phase+13+t) := by
  induction n with
  | zero => rw [Ruler.origin];exact ⟨u,fun t l => by omega⟩
  | succ n ih =>
    rw [steady,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨e,b,v⟩ := g.2
    obtain ⟨l,r⟩ := ih g.1 (fun t ht => h t (by omega))
    obtain ⟨s,t,y⟩ := (h n (by omega)).small
    constructor
    · have p := HiddenTile.Pace.join l t e
      exact p.next.trim (by decide) (v s y)
    intro k hk
    by_cases m : k<n
    · exact r _ m
    rw [show k=n by omega]
    exact ⟨_,fun i l' => l i (by omega),b⟩

private theorem flight_ok (h : (a.src.state i).On z j)
    (u : Strip z (j-1194) 1194 (layer a q (a.src.offset i)))
    (e : check a i q c=true) :
    (a.dst.state (a.send i)).On (frame z (flight a i)) (j-1194) ∧
    ∀k,k<flight a i →
      Border (frame z k) (j-1194) (a.src.phase+13+a.src.offset i+k) := by
  let m := j-1194
  have g : Has (view z m) 0 1194 (layer a q (a.src.offset i)) := by
    intro i l
    rw [view,Int.zero_add]
    exact (u i l).symm
  have r : Has (view z m) (0+↑(1194:Nat)) (a.src.state i).width (a.src.state i).code := by
    intro i l
    rw [view,show m+(0+↑(1194:Nat)+↑i)=j+↑i by unfold m;omega]
    exact (h i l).symm
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at e
  obtain ⟨p,v⟩ := (TagRelay.Sixteen.Ending.begin (g.append r)).advance e.2
  rw [Tap.plane] at p
  constructor
  · intro i l
    have y := p i l
    rw [Int.zero_add] at y
    exact y.symm
  intro t l
  refine ⟨evolve (seed a i q) t,?_,cleared e.1.2 l⟩
  intro k d
  have y := v t l k d
  rw [Tap.plane] at y
  exact y

theorem traverse (h : Edge z j a.src i) (u : Strip z (j-1194) 1194 q)
    (e : check a i q c=true) :
    Arrival z (j-1194) (a.src.phase+13) (a.dst.state (a.send i))
      (a.cost+a.dst.offset (a.send i)) := by
  have v := e
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
  obtain ⟨b,f⟩ := layers v.1.1 h.1 u
  obtain ⟨k,w⟩ := flight_ok h.2.1 b e
  obtain ⟨l,m,o⟩ := bounds a i
  rw [←Ruler.add,l] at k
  refine ⟨?_,k,by omega⟩
  intro t s
  by_cases p : t<a.src.offset i
  · exact f _ p
  have x := w (t-a.src.offset i) (by omega)
  rwa [←Ruler.add,show a.src.offset i+(t-a.src.offset i)=t by omega,
    show a.src.phase+13+a.src.offset i+(t-a.src.offset i)=a.src.phase+13+t by omega] at x

theorem move {p t r : Nat} {s : State} (h : Arrival z j p s (t+r)) {k : Nat}
    (l : (p+t)%34=k%34) : Arrival (run z t) (j+↑t) k s r := by
  refine ⟨?_,?_,by have := h.2.2;omega⟩
  · intro i u
    obtain ⟨q,g,e⟩ := (h.1 (t+i) (by omega)).small
    refine ⟨q,fun b v => ?_,?_⟩
    · have y := g b v
      rw [frame,run_add,show j+↑b+↑(t+i:Nat)=j+↑t+↑b+↑i by omega] at y
      exact y
    rw [e,HiddenFollow.Phase.pair,HiddenFollow.Phase.pair,
        show (p+(t+i))%34=(k+i)%34 by omega]
  intro i u
  have y := h.2.1 i u
  rw [frame,run_add,show j+↑i+↑(t+r:Nat)=j+↑t+↑i+↑r by omega] at y
  exact y

theorem travel (h : Edge z j a.src i) (u : ∀r,r<j → z r=load a q j w r)
    (e : check a i q c=true) :
    Edge (run z a.cost) (a.port j) a.dst (a.send i) ∧
    ∀r,r<a.port j → run z a.cost r=w r := by
  have s : Strip z (j-1194) 1194 q := by
    intro r l
    rw [u _ (by omega),load,if_neg (by omega),show (j-1194+↑r-(j-1194)).toNat=r by omega]
  have v := traverse h s e
  obtain ⟨_,k,_⟩ := bounds a i
  refine ⟨move v k,Dock.restore (p:=a.src.phase+13) ?_ ?_⟩
  · intro r l
    have : r<j-1194 := by unfold Part.port at l;omega
    rw [u _ (by omega),load,if_pos this]
  intro t l
  rw [Part.port,Int.add_sub_cancel]
  exact v.1 t (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Wheel
