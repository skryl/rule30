import Rule30.TwoSixValveMuxDeadline

/-!
Only the final three sentinel bits need direct simultaneous
comparison at startup. The prepared line checks all earlier
bits with the same latency as arming the original writer.
-/
namespace Rule30.Two.Six.Valve.Mux.Boot
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Scout (Found Line)
open Rail (tape)

def tail (x : Channels) (w : Tape) (i t : Nat) :=
  decide (∀ j : Fin 3, x t (i+j.val)=w (i+j.val))

def sync (s : Board) (z : Line) (r : Tape) (w : List Bool) (i : Nat) :=
  let x := fun t => Scout.taps s z (z.now+t)
  routed x r (tail x (tape w) i) i

variable {s : Board} {r : Tape} {w : List Bool} {i a n : Nat} {z : Line}

theorem recognize (h : Calibrated s) (f : Found s w.length z) (e : w.length=i+3)
    (p : Prepared s (tape w) i z r) (k : Nat) :
    sync s z r w i (k+i)=Scout.sync s z w k := by
  obtain ⟨a,g,l,y⟩ := p.ready h
  have d := exact_raw h y (z.now+k-a)
  rw [Nat.add_sub_of_le (by omega)] at d
  have v (j : Nat) (u : j<w.length) : tape w j=w[j] := by
    rw [tape,List.getElem?_eq_getElem u];rfl
  apply Bool.eq_iff_iff.mpr
  unfold sync
  rw [mapped (y:=physical s z.now) (fun _ _ b => f.signal h _ _ (by omega)),
    output h l (by omega),←d,tail,decide_eq_true_eq,Scout.sync,decide_eq_true_eq]
  constructor
  · rintro ⟨x,b⟩ j
    by_cases q : j.val<i
    · rw [f.signal h _ _ j.isLt,b _ q,v _ j.isLt]
    obtain ⟨u,t⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
    have c : Scout.taps s z (z.now+k) (i+u)=tape w (i+u) := x ⟨u,by omega⟩
    rw [←t,v _ j.isLt] at c
    exact c
  intro x
  constructor
  · intro j
    have l : i+j.val<w.length := by omega
    rw [v _ l];exact x ⟨_,l⟩
  intro j b
  have l : j<w.length := by omega
  rw [←f.signal h _ _ l,v _ l]
  exact x ⟨_,l⟩

theorem resync (h : Calibrated s) (f : Found s w.length z) (e : w.length=i+3)
    (p : Prepared s (tape w) i z r) (k : Nat) (x : Scout.sync s z w k=true) :
    Locked s r i (z.now+k) := by
  obtain ⟨a,g,l,_⟩ := p.ready h
  rw [←recognize h f e p] at x
  unfold sync at x
  rw [mapped (y:=physical s z.now) (fun _ _ b => f.signal h _ _ (by omega)),
    output h l (by omega)] at x
  have y := (aligned h l _).mpr x.2
  rw [Nat.add_sub_of_le (by omega)] at y
  exact y

theorem first (h : Calibrated s) (f : Found s w.length z) (e : w.length=i+3)
    (p : Prepared s (tape w) i z r) (k : Nat) :
    First (sync s z r w i) (k+i) ↔ First (Scout.sync s z w) k := by
  simp only [First,recognize h f e p]
  constructor
  · exact fun y => ⟨y.1,fun j l => (recognize h f e p _).symm.trans (y.2 (j+i) (by omega))⟩
  rintro ⟨x,b⟩
  refine ⟨x,?_⟩
  intro j l
  by_cases q : j<i
  · exact before q
  rw [←Nat.sub_add_cancel (Nat.le_of_not_lt q),recognize h f e p,b _ (by omega)]

theorem launch {m : Nat} {p : Ray.Table m} {c : Ray.State m} {u : Pipe.Unit m}
    (h : Calibrated s) (g : Scout.Prime s p c u) :
    let w := Log.input p c
    ∃ z r, Found s w.length z ∧ Prepared s (tape w) u.port.width z r ∧
    ∃ t, First (sync s z r w u.port.width) t ∧ u.port.now=z.now+t ∧
    ∃ a, u.port.now=a+u.port.width ∧ Locked s r u.port.width a := by
  obtain ⟨z,f,n,y,v,rfl⟩ := g
  let w := Log.input p c
  have b : w.length=w.length-3+3 := by rw [show w=Log.input p c from rfl,Log.input,Log.size];omega
  have d : Found s (w.length-3+3) z := by rw [←b];exact f
  obtain ⟨r,l⟩ := prepare h d (tape w)
  exact ⟨_,_,f,l,n+(w.length-3),(first h f b l n).mpr ⟨y,v⟩,
    Nat.add_assoc _ _ _,_,rfl,resync h f b l n y⟩

end Rule30.Two.Six.Valve.Mux.Boot
