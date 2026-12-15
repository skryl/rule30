import Rule30.TwoSixValveTrackEngine

/-!
Load one bit of the received program at a time. Once the
protected prefix is complete, compare the three sentinel
bits and keep the same reference. No old tap is revisited.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray.Field (Board Calibrated)
open Ray (Table)
open Log (address Entry)
open Rail (tape)

inductive Load (s : Board) (w : List Bool) : Nat → Port → Prop where
  | start : Load s w 0 ⟨0,[],w.length⟩
  | more {i : Nat} {u v : Port} :
      Load s w i u → Move s u 0 1 (fun _ => tape w i) 1 v → Load s w (i+1) v

variable {s : Board} {w : List Bool} {i m : Nat} {u v : Port}

theorem load (h : Calibrated s) (w : List Bool) (i : Nat) : ∃ u, Load s w i u := by
  induction i with
  | zero => exact ⟨_,.start⟩
  | succ i ih =>
    obtain ⟨u,g⟩ := ih
    have y {n : Nat} {p : Port} (e : Load s w n p) : Valid s p := by
      induction e with
      | start => exact ⟨h,rfl⟩
      | more _ r ih => exact (r.result ih (by decide)).1
    obtain ⟨v,f⟩ := (y g).move 0 1 (fun _ => tape w i) 1
    exact ⟨_,g.more f⟩

theorem Load.unique (a : Load s w i u) (b : Load s w i v) : u=v := by
  induction a generalizing v with
  | start => cases b;rfl
  | more _ e ih =>
    cases b with
    | more y g =>
      rw [←ih y] at g
      exact e.unique g

theorem Load.ready (h : Calibrated s) (e : Load s w i u) :
    Valid s u ∧ u.width=i ∧ ∀ j, j<i → Pipe.input s u.now j=tape w j := by
  induction e with
  | start => exact ⟨⟨h,rfl⟩,rfl,fun _ l => by omega⟩
  | @more i u v _ g ih =>
    obtain ⟨l,k,_,_,x,_⟩ := g.result ih.1 (by decide)
    refine ⟨l,by rw [k,ih.2.1],?_⟩
    intro j d
    by_cases q : j=i
    · subst j
      have y := x 0 (by decide)
      rw [ih.2.1,Nat.add_zero] at y
      exact y
    rw [g.kept ih.1 (by decide) (by rw [ih.2.1];omega)]
    exact ih.2.2 _ (by omega)

def Prime (s : Board) (w : List Bool) (a : Entry m) (p : Machine m) :=
  let i := w.length-3
  ∃ u v, Load s w i u ∧ Move s u 0 3 (fun j => tape w (i+j)) 0 v ∧
    p=⟨v,a.1,a.1.val+1,a.2.length⟩

variable {a : Entry m} {p q : Machine m}

theorem prime (h : Calibrated s) (w : List Bool) (a : Entry m) : ∃ p, Prime s w a p := by
  obtain ⟨u,y⟩ := load h w (w.length-3)
  obtain ⟨v,g⟩ := (y.ready h).1.move 0 3 (fun j => tape w (w.length-3+j)) 0
  exact ⟨_,u,v,y,g,rfl⟩

theorem Prime.unique (x : Prime s w a p) (y : Prime s w a q) : p=q := by
  obtain ⟨_,_,l,e,rfl⟩ := x
  obtain ⟨_,_,k,f,rfl⟩ := y
  rw [l.unique k] at e
  rw [e.unique f]

theorem Prime.loaded (h : Calibrated s) (x : Prime s w a p) :
    Valid s p.port ∧ p.port.width=w.length-3 ∧
    (∀ j (l : j<w.length), (s.after p.port.now).read j=w[j]) ∧
    (∃ z, Listen s p.port z) ∧ p.pc=a.1 ∧ p.first=a.1.val+1 ∧ p.digits=a.2.length := by
  obtain ⟨u,v,m,y,rfl⟩ := x
  obtain ⟨e,k,g⟩ := m.ready h
  obtain ⟨l,d,_,_,a,z,f,t⟩ := y.result e (by decide)
  rw [Nat.add_zero] at d
  refine ⟨l,d.trans k,?_,⟨z,?_,?_⟩,rfl,rfl,rfl⟩
  · intro j b
    change (s.after v.now).read j=_
    rw [←Pipe.read h]
    have p : tape w j=w[j] := by rw [tape,List.getElem?_eq_getElem b];rfl
    rw [←p]
    by_cases r : j<u.width
    · rw [y.kept e (by decide) r,g j (by omega)]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
    rw [a q (by omega),k]
  · change Found s (v.width+3) z
    rw [d];exact f
  change z.now+distance z≤v.now
  unfold launch at t
  omega

theorem Prime.initial {P : Table m} {c : Ray.State m} (h : Calibrated s)
    (e : Prime s (Log.input P c) (Finite.initial c) p) : Encodes s p (Finite.initial c) := by
  obtain ⟨g,k,t,l,x,b,d⟩ := e.loaded h
  have y := (Pilot.aligned_read t).2
  have q := Pilot.full P c
  let o := Ray.ROM.length m
  let ds := Log.raw (Finite.initial c)
  have r : Log.Holds (s.after p.port.now) o ds := by
    refine ⟨h.after _,q.symbols,?_,?_⟩
    · intro j u
      exact (y _ (Nat.le_of_lt u)).trans (q.word j u)
    exact (y _ (Nat.le_refl _)).trans q.endAt
  have z : (Log.input P c).length=address o ds.length+3 := by
    rw [Log.input,Log.size,Log.header_length]
    unfold address ds o;omega
  have f : 0<p.port.width := by
    rw [k,z,Nat.add_sub_cancel]
    simp only [ds,Log.raw,List.length_append,Log.labels,List.length_replicate,address]
    omega
  refine ⟨Log.valid.initial c,x,d,Log.labels c.pc,⟨g,f,?_,r,l⟩,?_⟩
  · rw [k,z,Nat.add_sub_cancel];rfl
  simp only [Log.labels,List.length_replicate]
  exact b

end Rule30.Two.Six.Valve.Track
