import Rule30.TwoSixValveScoutWire

/-!
Every successful write makes the next port available. The
positions needed for its delayed reads have all been discovered
by the accepted tick, before extension of the phase registers.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)
open Log (address Holds)
open Pipe (Port station)

structure Ready (s : Board) (o : Nat) (w : List Nat) (u : Port) : Prop where
  good : Calibrated s
  enough : 10≤address o w.length
  anchor : ∃ a, Holds (s.after a) o w ∧ u=station s (address o w.length) a ∧
    ∃ z, Found s (address o w.length+3) z ∧ z.now≤a

inductive Pass (s : Board) : Port → List Nat → Port → Prop where
  | nil (u : Port) : Pass s u [] u
  | cons {u v z : Port} {d : Nat} {ds : List Nat} :
      Move s u 0 d v → Pass s v ds z → Pass s u (d::ds) z

variable {s : Board} {o j lag d : Nat} {u v r : Port} {w ds : List Nat}

theorem Ready.earlier (h : Ready s o w u) :
    ∃ z, Found s (u.width+3) z ∧ z.now+u.width≤u.now := by
  obtain ⟨a,_,rfl,z,f,l⟩ := h.anchor
  exact ⟨z,f,Nat.add_le_add_right l _⟩

theorem Ready.write (h : Ready s o w u) (l : d<7) (lag : Nat) :
    ∃ v, Move s u lag d v ∧ Ready s o (w++[d]) v := by
  obtain ⟨a,g,rfl,_⟩ := h.anchor
  let i := address o w.length
  let p := station s i a
  have y : 10≤i := h.enough
  have z := Pipe.start_ready h.good g (by omega)
  obtain ⟨b,f⟩ := available h.good (i+6) (p.now+lag)
  have t := f.later
  have x : a≤b := by simp only [p,station] at t;omega
  obtain ⟨n,e⟩ := eventual z d b
  obtain ⟨k,j,time,locked,word⟩ := accepted z l x e
  have count : address o (w++[d]).length=i+3 := by
    simp only [i,address,List.length_append,List.length_singleton];omega
  refine ⟨Pipe.add s p (b+n),?_,h.good,by omega,k,word,?_,?_⟩
  · apply (move_iff h.good).mpr
    refine ⟨b,f,n,?_⟩
    rw [Nat.add_sub_of_le (show (station s (address o w.length) a).now≤b by
        exact Nat.le_trans (Nat.le_add_right _ _) t)]
    exact ⟨e,rfl⟩
  · rw [time,count]
    exact Pipe.assemble (u:=p) locked
  obtain ⟨q,v,y⟩ := f
  rw [count,show i+3+3=i+6 by omega]
  exact ⟨q,v,by omega⟩

theorem Ready.send (h : Ready s o w u) (l : Log.legal ds) :
    ∃ v, Pass s u ds v ∧ Ready s o (w++ds) v := by
  induction ds generalizing u w with
  | nil => exact ⟨_,.nil _,by rw [List.append_nil];exact h⟩
  | cons d ds ih =>
    obtain ⟨e,f⟩ := Log.legal_cons.mp l
    obtain ⟨v,x,y⟩ := h.write e 0
    obtain ⟨z,t,a⟩ := ih y f
    rw [List.append_assoc,List.singleton_append] at a
    exact ⟨z,.cons x t,a⟩

theorem Pass.unique (h : Calibrated s) (a : Pass s u ds v) (b : Pass s u ds r) : v=r := by
  induction a with
  | nil => cases b;rfl
  | cons x _ ih =>
    cases b with
    | cons g y =>
      rw [←Move.unique h x g] at y
      exact ih y

theorem Ready.letter (h : Ready s o w u) (l : j<w.length) : Pipe.letter s u o j=w[j] := by
  obtain ⟨a,g,rfl,_⟩ := h.anchor
  rw [Pipe.letter_eq h.good]
  exact g.word _ l

theorem Ready.delay (h : Ready s o w u) {j : Nat} (l : j<u.width+3) :
    ∃ z, Found s (u.width+3) z ∧
    Pipe.raw s u j=Pipe.shift (Pipe.live s (z.sites j)) z.now u.width (u.now-z.now) := by
  obtain ⟨z,f,b⟩ := h.earlier
  refine ⟨z,f,?_⟩
  rw [f.taps h.good j l,Pipe.raw,Pipe.saved]
  have g := Pipe.armed_late (Pipe.live s (s.tap j)) z.now u.width (u.now-u.width) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at g
  exact g.symm

end Rule30.Two.Six.Valve.Scout
