import Rule30.TwoSixValveScoutEngine

/-!
After the input taps have been discovered, accept their first
simultaneous raw input match. The program table comes from that
match. Arm the protected phases on the following staggered ticks.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray (Table)
open Ray.Field (Board Calibrated)
open Log (address)
open Rail (tape)

def sync (s : Board) (z : Line) (w : List Bool) (n : Nat) :=
  decide (∀ j : Fin w.length, taps s z (z.now+n) j.val=w[j.val])

def fire (s : Board) (z : Line) (i a : Nat) : Pipe.Port :=
  ⟨i,fun j => if j<i then taps s z (a+j) j else false,a+i⟩

variable {m : Nat}

def Prime (s : Board) (p : Table m) (c : Ray.State m) (u : Pipe.Unit m) :=
  let w := Log.input p c
  ∃ z, Found s w.length z ∧ ∃ n, sync s z w n=true ∧
    (∀ j<n, sync s z w j=false) ∧
    u=⟨fire s z (w.length-3) (z.now+n),c.pc,c.pc.val+1,c.x+c.y+1⟩

variable {s : Board} {i n : Nat} {z : Line} {w : List Bool}

theorem mapped (h : Calibrated s) (f : Found s w.length z) (g : sync s z w n=true) :
    ∀ j (l : j<w.length), (s.after (z.now+n)).read j=w[j] := by
  rw [sync,decide_eq_true_eq] at g
  intro j l
  rw [←Pipe.read h,←f.signal h _ _ l]
  exact g ⟨j,l⟩

theorem fire_eq (h : Calibrated s) (f : Found s i z) (a : Nat) :
    fire s z (i-3) a=Pipe.station s (i-3) a := by
  unfold fire Pipe.station
  congr 1
  funext j
  split
  · rw [f.signal h _ _ (by omega)]
    rfl
  rfl

theorem match_event (h : Calibrated s) (f : Found s w.length z) :
    ∃ n, sync s z w n=true ∧ ∀ j<n, sync s z w j=false := by
  obtain ⟨_,g⟩ := h.rays.finds 0 z.now w.length (tape w)
  apply least
  refine ⟨Transit.Front.find s.row 1 s.tap 0 z.now (tape w) w.length,?_⟩
  rw [sync,decide_eq_true_eq]
  intro j
  rw [f.signal h _ _ j.isLt]
  have t := g j j.isLt
  simp only [Transit.Front.sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add,tape,
    List.getElem?_eq_getElem j.isLt,Option.getD_some] at t
  exact t

variable {p : Table m} {c : Ray.State m} {u v : Pipe.Unit m}

theorem launch (h : Calibrated s) (p : Table m) (c : Ray.State m) : ∃ u, Prime s p c u := by
  obtain ⟨z,f⟩ := exists_line h (Log.input p c).length
  obtain ⟨k,x,y⟩ := match_event h f
  exact ⟨_,z,f,k,x,y,rfl⟩

theorem Prime.unique (x : Prime s p c u) (y : Prime s p c v) : u=v := by
  obtain ⟨z,f,a,g,e,rfl⟩ := x
  obtain ⟨z',f',b,g',e',rfl⟩ := y
  have t := f.unique f'
  subst z'
  rcases Nat.lt_trichotomy a b with l|l|l
  · exact False.elim (Bool.noConfusion (g.symm.trans (e' a l)))
  · rw [l]
  exact False.elim (Bool.noConfusion (g'.symm.trans (e b l)))

theorem program (_f : Found s (Log.input p c).length z) (g : sync s z (Log.input p c) n=true) :
    Ray.ROM.decode (taps s z (z.now+n)) m=p := by
  rw [sync,decide_eq_true_eq] at g
  have t (j) (l : j<(Log.input p c).length) :
      taps s z (z.now+n) j=(Log.input p c)[j] := g ⟨j,l⟩
  exact Ray.ROM.recover (Pilot.aligned_read t).1

theorem Prime.initial (h : Calibrated s) (e : Prime s p c u) :
    Encodes s u (Finite.initial c) := by
  obtain ⟨z,f,n,g,_,rfl⟩ := e
  have y := (Pilot.aligned_read (mapped h f g)).2
  have q := Pilot.full p c
  let o := Ray.ROM.length m
  let ds := Log.raw (Finite.initial c)
  let a := z.now+n
  have x : Log.Holds (s.after a) o ds := by
    refine ⟨h.after _,q.symbols,?_,?_⟩
    · intro j l
      exact (y _ (Nat.le_of_lt l)).trans (q.word j l)
    exact (y _ (Nat.le_refl _)).trans q.endAt
  have b : (Log.input p c).length=address o ds.length+3 := by
    rw [Log.input,Log.size,Log.header_length]
    unfold address ds o;omega
  have l : 10≤address o ds.length := by
    have k := Pipe.enough c 0
    have t := (Finite.record p c 0).2.2.2
    change (Finite.initial c).2.length=c.x+c.y+1 at t
    simp only [o,ds,Log.raw,List.length_append,Log.labels,List.length_replicate,t]
    exact k
  refine ⟨Log.valid.initial c,rfl,?_,Log.labels c.pc,?_,?_⟩
  · exact (Finite.record p c 0).2.2.2.symm
  · refine ⟨h,l,a,x,?_,z,by rw [b] at f;exact f,by unfold a;omega⟩
    rw [fire_eq h f,b,Nat.add_sub_cancel];rfl
  simp only [Log.labels,List.length_replicate]

end Rule30.Two.Six.Valve.Scout
